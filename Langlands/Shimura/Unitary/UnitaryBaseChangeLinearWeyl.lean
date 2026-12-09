import Langlands.Shimura.Unitary.UnitaryBaseChangeLinearIwasawa
import Langlands.Shimura.Unitary.UnitaryBaseChangeNorm
import Langlands.Shimura.Unitary.KottwitzSplitChartSatakeWeights
import Langlands.Shimura.Satake.CartanSatake
import Langlands.Representation.Hecke.LevelHeckeCornerLinear
import Langlands.Representation.Conductor.OrderedUnramifiedProductComparison
import Langlands.Global.CompletionResidueAdic

/-! # Weyl invariance of the linear Satake transform

See `UnitaryBaseChangeLinearWeyl.md`.
-/

noncomputable section

open NumberField IsDedekindDomain
open Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.Global.AdelicFunctoriality (FinitePlacesAbove)
open Langlands.Unramified Langlands.Shimura.SatakeAlgebra Langlands.Shimura.LevelHecke
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzUnramified KottwitzDual KottwitzLocal

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance] splitGeometricBaseAlgebra

section LocalSection

variable {p r : ℕ} [Fact p.Prime] (F : PadicField p)

private theorem sum_sphericalSection_reindex (a : LevelHeckeAlgebra ℚ (sphericalSubgroup F r))
    (z : Fin (r + 1) → ℂˣ) (s : Equiv.Perm (Fin (r + 1))) :
    (heckeFun a).sum (fun q x => (x : ℂ) * sphericalPrincipalSeriesSection F (z ∘ s) q.out) =
      (heckeFun a).sum (fun q x => (x : ℂ) * sphericalPrincipalSeriesSection F z q.out) := by
  let K := sphericalOpenSubgroup F r
  let aC : LevelHeckeAlgebra ℂ (sphericalSubgroup F r) := by
    let b := (heckeFun a).mapRange (fun x : ℚ => (x : ℂ)) Rat.cast_zero
    refine ⟨b, ?_⟩
    apply (Representation.mem_invariants _ _).mpr
    intro k
    ext q
    obtain ⟨x, rfl⟩ : ∃ x : GeneralLinear (r + 1) F.Carrier ⧸ sphericalSubgroup F r,
        q = (k : GeneralLinear (r + 1) F.Carrier) • x :=
      ⟨(k : GeneralLinear (r + 1) F.Carrier)⁻¹ • q, (smul_inv_smul _ _).symm⟩
    let g : GeneralLinear (r + 1) F.Carrier := k
    change Finsupp.mapDomain (fun q : _ ⧸ sphericalSubgroup F r => g • q) b (g • x) = b (g • x)
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
    change (heckeFun a x : ℂ) = (heckeFun a ((k : GeneralLinear (r + 1) F.Carrier) • x) : ℂ)
    rw [heckeFun_smul a k.2 x]
  let f : SphericalHeckeAlgebra F r :=
    Hecke.LevelCorner.linearEquiv (sphericalHaar F r) K (sphericalOpenSubgroup_isCompact F r) aC
  have hf (g : GeneralLinear (r + 1) F.Carrier) : f g = (heckeFun a (g : _ ⧸ K.toSubgroup) : ℂ) := by
    calc
      f g = ((sphericalHaar F r).real (K : Set _) : ℂ)⁻¹ * aC.1 (g : _ ⧸ K.toSubgroup) :=
        Hecke.LevelCorner.linearEquiv_apply (sphericalHaar F r) K
          (sphericalOpenSubgroup_isCompact F r) aC g
      _ = _ := by
        rw [sphericalHaar_real_self, Complex.ofReal_one, inv_one, one_mul]
        rfl
  have hsum (y : Fin (r + 1) → ℂˣ) :
      ∫ g, f g * sphericalPrincipalSeriesSection F y g ∂(sphericalHaar F r) =
        (heckeFun a).sum fun q x => (x : ℂ) * sphericalPrincipalSeriesSection F y q.out := by
    simp_rw [hf]
    exact integral_cosetFunction_mul K.isOpen _ (sphericalHaar_self F r) (heckeFun a) _
      (fun g k hk => sphericalPrincipalSeriesSection_rightInvariant F y g ⟨k, hk⟩)
  obtain ⟨ω, hω⟩ := (satakeCharacter p F r).1 (Eigenvalues.ofTuple z)
  have hw : IsSatakeCharacter F r (Eigenvalues.ofTuple (z ∘ s)) ω := by
    rwa [Eigenvalues.ofTuple_reindex]
  rw [← hsum, ← hsum, ← satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F _ ω hw,
    ← satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F _ ω hω]

end LocalSection

section Completion

open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {p r : ℕ} [Fact p.Prime]

local notation "vₚ" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K vₚ
local notation "F" => splitPlaceField (p := p) (K := K)
local notation "L" => LinearPoints K (r + 1) p
local notation "J" => linearLevel K (r + 1) p
local notation "Q" => L ⧸ J

variable (K p) in
private structure PlaceEmbeddings where
  hom (w : W) : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p
  detectsIntegers (w : W) (x : w.1.adicCompletion K) :
    hom w x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K

private theorem completionIntegers_eq (emb : PlaceEmbeddings K p) (w : W) :
    (F w).canonicalTopologicalData.Integers = (w.1.adicCompletionIntegers K).toSubring :=
  SetLike.ext (mem_splitPlaceField_integers_iff w (emb.hom w) (emb.detectsIntegers w))

private theorem completionResidueCardinality (emb : PlaceEmbeddings K p) (w : W) :
    (F w).canonicalTopologicalData.residueCardinality = p ^ inertiaDegree w := by
  rw [← residueCardinality_eq_pow_inertiaDegree w]
  exact (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
    (RingEquiv.subringCongr (completionIntegers_eq emb w))).toEquiv).trans
      (CompletionResidue.card_adicResidueField K w.1)

private def placeProjection (w : W) : L →* GeneralLinear (r + 1) (F w).Carrier :=
  (Pi.evalMonoidHom (fun v => GeneralLinear (r + 1) (F v).Carrier) w).comp
    (MulEquiv.piUnits (M := fun v : W => Matrix (Fin (r + 1)) (Fin (r + 1)) (F v).Carrier)).toMonoidHom

private def assemblePlaces (g : ∀ w : W, GeneralLinear (r + 1) (F w).Carrier) : L :=
  (MulEquiv.piUnits (M := fun w : W =>
    Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K))).symm g

private theorem mem_linearLevel_iff (emb : PlaceEmbeddings K p) (g : L) :
    g ∈ J ↔ ∀ w : W, placeProjection w g ∈ sphericalSubgroup (F w) r := by
  simp only [sphericalSubgroup, Conductor.mem_integralSubgroup]
  change ((∀ w : W, ∀ i j, (g.val w) i j ∈ w.1.adicCompletionIntegers K) ∧
      (∀ w : W, ∀ i j, (g.inv w) i j ∈ w.1.adicCompletionIntegers K)) ↔
    ∀ w : W, (∀ i j, (g.val w) i j ∈ (F w).canonicalTopologicalData.Integers) ∧
      (∀ i j, (g.inv w) i j ∈ (F w).canonicalTopologicalData.Integers)
  simp only [completionIntegers_eq emb]
  exact ⟨fun h w => ⟨h.1 w, h.2 w⟩, fun h => ⟨fun w => (h w).1, fun w => (h w).2⟩⟩

private abbrev PlaceCoset (w : W) (r : ℕ) := GeneralLinear (r + 1) (F w).Carrier ⧸
  sphericalSubgroup (F w) r

local notation "Qw" => PlaceCoset (r := r)

private def placeCosets (emb : PlaceEmbeddings K p) : Q ≃ ∀ w : W, Qw w where
  toFun := Quotient.lift (fun g : L => fun w => (placeProjection w g : Qw w)) (by
    intro g h hgh
    funext w
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact (mem_linearLevel_iff emb _).mp (QuotientGroup.leftRel_apply.mp hgh) w)
  invFun q := QuotientGroup.mk (s := J) (assemblePlaces fun w => (q w).out)
  left_inv := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply QuotientGroup.eq.mpr
      apply (mem_linearLevel_iff emb _).mpr
      intro w
      rw [map_mul, map_inv]
      apply QuotientGroup.eq.mp
      change (QuotientGroup.mk ((placeProjection w g : Qw w).out) : Qw w) =
        QuotientGroup.mk (placeProjection w g)
      exact QuotientGroup.out_eq' _
  right_inv q := funext (fun w => QuotientGroup.out_eq' (q w))

private theorem placeCosets_smul (emb : PlaceEmbeddings K p) (g : L) (q : Q) (w : W) :
    placeCosets emb (g • q) w = placeProjection w g • placeCosets emb q w := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    change (placeProjection w (g * h) : Qw w) =
      (placeProjection w g * placeProjection w h : GeneralLinear (r + 1) (F w).Carrier)
    rw [map_mul]

private theorem regularElementaryRho_eq (ν : Fin (r + 1) → ℤ) :
    regularElementaryRho ν = ∑ k : Fin (r + 1), ν k * ((r : ℤ) - 2 * (k : ℤ)) := by
  calc
    regularElementaryRho ν =
        -(∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j), (ν j - ν i)) := by
      rw [regularElementaryRho, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (neg_sub (ν j) (ν i)).symm
    _ = ∑ k : Fin (r + 1), ν k * ((r : ℤ) - 2 * (k : ℤ)) := by
      rw [Conductor.OrderedUnramifiedProductComparison.pairSum_eq, neg_neg]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

local notation "Z" => W → Fin (r + 1) → ℂˣ

/-- The Laurent character of an exponent tuple on the group of nonzero Satake parameters. -/
def linearMonomial (b : Exponents K (r + 1) p) : Z →* ℂ where
  toFun z := ∏ w, ∏ k, (z w k : ℂ) ^ b w k
  map_one' := by simp
  map_mul' z z' := by
    simp only [Pi.mul_apply, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]

private theorem prod_sphericalSection_eq_monomial (emb : PlaceEmbeddings K p)
    (hp : IsUnramifiedAt vₚ K) (z : Z) (q : Q) :
    (∏ w, sphericalPrincipalSeriesSection (F w) (z w) (placeCosets emb q w).out) =
      (Real.sqrt (p : ℝ) : ℂ) ^ (-rhoPairing ((linearIwasawaExponents hp).exponent q)) *
        linearMonomial ((linearIwasawaExponents hp).exponent q) z := by
  let b := (linearIwasawaExponents hp).exponent q
  obtain ⟨t, u, ht, hu, hq⟩ := ((linearIwasawaExponents hp).exponent_spec q b).mp rfl
  have hsection (w : W) :
      sphericalPrincipalSeriesSection (F w) (z w) (placeCosets emb q w).out =
        (Real.sqrt (p : ℝ) : ℂ) ^ ((inertiaDegree w : ℤ) * -regularElementaryRho (b w)) *
          ∏ k, (z w k : ℂ) ^ b w k := by
    let g := placeProjection w (t * u)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (sphericalSubgroup (F w) r) g
    have hcoset : placeCosets emb q w = (g : Qw w) := by rw [hq]; rfl
    rw [hcoset, hk, sphericalPrincipalSeriesSection_rightInvariant (F w) (z w) g
      (show sphericalOpenSubgroup (F w) r from k)]
    have hentry (i j : Fin (r + 1)) :
        g.val i j = (p : w.1.adicCompletion K) ^ b w i * u.val w i j := by
      change ((t.val w) * (u.val w)) i j = _
      rw [ht w, Matrix.diagonal_mul]
    have hup : g.val.IsUpperTriangular := by
      intro i j hij
      rw [hentry, hu.2 w i j hij, mul_zero]
      rfl
    have hord (i : Fin (r + 1)) : (F w).canonicalTopologicalData.ord (g.val i i) = b w i := by
      rw [hentry, hu.1 w i, mul_one]
      exact ord_prime_zpow (splitPlaceField_ramificationIndex w hp (emb.hom w)
        (emb.detectsIntegers w)) _
    rw [sphericalPrincipalSeriesSection_of_isUpperTriangular (F w) r (z w) g hup (b w) hord,
      completionResidueCardinality emb, sqrt_natCast_pow, Complex.ofReal_pow, ← zpow_natCast,
      ← zpow_mul]
  change _ = (Real.sqrt (p : ℝ) : ℂ) ^ (-rhoPairing b) * linearMonomial b z
  rw [Finset.prod_congr rfl (fun w _ => hsection w), Finset.prod_mul_distrib]
  have hrho : (∑ w, (inertiaDegree w : ℤ) * -regularElementaryRho (b w)) = -rhoPairing b := by
    rw [rhoPairing, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    simp only [mul_neg, regularElementaryRho_eq, Finset.mul_sum, ← mul_assoc,
      show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by omega]
  have hbase : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
  have hpow (s : Finset W) :
      (∏ w ∈ s, (Real.sqrt (p : ℝ) : ℂ) ^
        ((inertiaDegree w : ℤ) * -regularElementaryRho (b w))) =
        (Real.sqrt (p : ℝ) : ℂ) ^
          (∑ w ∈ s, (inertiaDegree w : ℤ) * -regularElementaryRho (b w)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw ih => rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, zpow_add₀ hbase]
  rw [hpow, hrho]
  rfl

private def sectionSum (emb : PlaceEmbeddings K p) (a : LevelHeckeAlgebra ℚ J) (z : Z) : ℂ :=
  (heckeFun a).sum fun q x => (x : ℂ) *
    ∏ w, sphericalPrincipalSeriesSection (F w) (z w) (placeCosets emb q w).out

private theorem sectionSum_reindexAt (emb : PlaceEmbeddings K p)
    (a : LevelHeckeAlgebra ℚ J) (z y : Z) (w : W) (s : Equiv.Perm (Fin (r + 1)))
    (hAt : y w = z w ∘ s) (hAway : ∀ j : W, j ≠ w → y j = z j) :
    sectionSum emb a y = sectionSum emb a z := by
  classical
  let V := ∀ j : {j : W // j ≠ w}, Qw j.1
  let S : Q ≃ V × Qw w := (placeCosets emb).trans
    ((Equiv.piSplitAt w (fun j => Qw j)).trans (Equiv.prodComm _ _))
  let f := Finsupp.equivMapDomain S (heckeFun a)
  let other (y : Z) (v : V) : ℂ :=
    ∏ j : {j : W // j ≠ w}, sphericalPrincipalSeriesSection (F j.1) (y j.1) (v j).out
  let atPlace (y : Z) (q : Qw w) (x : ℚ) : ℂ :=
    (x : ℂ) * sphericalPrincipalSeriesSection (F w) (y w) q.out
  have hsum (y : Z) :
      sectionSum emb a y = f.curry.sum (fun v g => other y v * g.sum (atPlace y)) := by
    calc
      sectionSum emb a y = f.sum (fun q x => other y q.1 * atPlace y q.2 x) := by
        dsimp only [f]
        rw [Finsupp.sum_equivMapDomain, sectionSum]
        apply Finsupp.sum_congr
        intro q _
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ w]
        change (heckeFun a q : ℂ) * (_ * other y (S q).1) =
          other y (S q).1 * atPlace y (S q).2 (heckeFun a q)
        unfold atPlace
        rw [← mul_assoc, mul_comm]
        rfl
      _ = _ := by
        rw [← Finsupp.sum_curry_index f (fun v q x => other y v * atPlace y q x)]
        apply Finsupp.sum_congr
        intro v _
        exact (Finset.mul_sum _ _ _).symm
  let slice (v : V) : LevelHeckeAlgebra ℚ (sphericalSubgroup (F w) r) := by
    refine ⟨f.curry v, (Representation.mem_invariants _ _).mpr ?_⟩
    intro k
    let gAt := Pi.mulSingle (M := fun j : W => GeneralLinear (r + 1) (F j).Carrier) w k.1
    let g : L := assemblePlaces gAt
    have hg (j : W) : placeProjection j g = gAt j := rfl
    have hgJ : g ∈ J := (mem_linearLevel_iff emb g).mpr (by
      intro j
      rw [hg]
      by_cases hj : j = w
      · subst j
        simpa only [gAt, Pi.mulSingle_eq_same] using k.2
      · rw [show gAt j = 1 by simp only [gAt, Pi.mulSingle_eq_of_ne hj]]
        exact (sphericalSubgroup (F j) r).one_mem)
    have hS (q : Q) : S (g • q) = ((S q).1, k.1 • (S q).2) := by
      apply Prod.ext
      · funext j
        change placeCosets emb (g • q) j.1 = placeCosets emb q j.1
        rw [placeCosets_smul, hg, show gAt j.1 = 1 by simp only [gAt, Pi.mulSingle_eq_of_ne j.2],
          one_smul]
      · change placeCosets emb (g • q) w = k.1 • placeCosets emb q w
        rw [placeCosets_smul, hg, show gAt w = k.1 by simp only [gAt, Pi.mulSingle_eq_same]]
    ext q
    obtain ⟨b, rfl⟩ : ∃ b : Qw w, q = k.1 • b :=
      ⟨k.1⁻¹ • q, (smul_inv_smul _ _).symm⟩
    change Finsupp.mapDomain (fun q : Qw w => k.1 • q) (f.curry v) (k.1 • b) =
      f.curry v (k.1 • b)
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective k.1)]
    change heckeFun a (S.symm (v, b)) = heckeFun a (S.symm (v, k.1 • b))
    have hact : S.symm (v, k.1 • b) = g • S.symm (v, b) := by
      apply S.injective
      rw [hS, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hact, heckeFun_smul a hgJ]
  have hother (v : V) : other y v = other z v :=
    Finset.prod_congr rfl fun j _ => by rw [hAway j.1 j.2]
  rw [hsum y, hsum z]
  apply Finsupp.sum_congr
  intro v _
  rw [hother]
  congr 1
  change (f.curry v).sum (fun q x => (x : ℂ) * sphericalPrincipalSeriesSection (F w) (y w) q.out) =
    (f.curry v).sum (fun q x => (x : ℂ) * sphericalPrincipalSeriesSection (F w) (z w) q.out)
  rw [hAt]
  change (heckeFun (slice v)).sum _ = (heckeFun (slice v)).sum _
  exact sum_sphericalSection_reindex (F w) (slice v) (z w) s

private theorem sectionSum_reindex (emb : PlaceEmbeddings K p) (a : LevelHeckeAlgebra ℚ J)
    (z : Z) (s : W → Equiv.Perm (Fin (r + 1))) :
    sectionSum emb a (fun w => z w ∘ s w) = sectionSum emb a z := by
  classical
  let reindex (t : Finset W) : Z := fun w => if w ∈ t then z w ∘ s w else z w
  have h (t : Finset W) : sectionSum emb a (reindex t) = sectionSum emb a z := by
    induction t using Finset.induction_on with
    | empty => simp only [reindex, Finset.notMem_empty, ite_false]
    | insert w t hw ih =>
      refine (sectionSum_reindexAt emb a (reindex t) (reindex (insert w t)) w (s w) ?_ ?_).trans ih
      · simp only [reindex, Finset.mem_insert_self, ite_true, hw, ite_false]
      · intro v hv
        simp only [reindex, Finset.mem_insert, hv, false_or]
  simpa only [reindex, Finset.mem_univ, ite_true] using h Finset.univ

omit [IsTotallyComplex K] in
private theorem linearMonomial_injective :
    Function.Injective (linearMonomial : Exponents K (r + 1) p → Z →* ℂ) := by
  classical
  intro a b hab
  funext w k
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  let z : Z := Pi.mulSingle w (Pi.mulSingle k two)
  have hz (c : Exponents K (r + 1) p) : linearMonomial c z = (2 : ℂ) ^ c w k := by
    change (∏ v, ∏ j, (z v j : ℂ) ^ c v j) = _
    rw [Finset.prod_eq_single_of_mem w (Finset.mem_univ _) (fun v _ hv => by
      simp [z, Pi.mulSingle_eq_of_ne hv])]
    simp only [z, Pi.mulSingle_eq_same]
    rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _) (fun j _ hj => by
      simp [Pi.mulSingle_eq_of_ne hj])]
    rw [Pi.mulSingle_eq_same]
    rfl
  have h := congrArg (fun f : Z →* ℂ => f z) hab
  rw [hz a, hz b] at h
  apply zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h

private def evaluate (P : Exponents K (r + 1) p →₀ ℂ) (z : Z) : ℂ :=
  P.sum fun b x => x * linearMonomial b z

omit [IsTotallyComplex K] in
private theorem evaluate_injective :
    Function.Injective (evaluate : (Exponents K (r + 1) p →₀ ℂ) → Z → ℂ) := by
  have h := (linearIndependent_monoidHom Z ℂ).comp linearMonomial linearMonomial_injective
  intro P P' heq
  apply h
  funext z
  simpa only [Finsupp.linearCombination_apply, evaluate, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul] using congrFun heq z

private theorem evaluate_linearSatake (emb : PlaceEmbeddings K p) (hp : IsUnramifiedAt vₚ K)
    (a : LevelHeckeAlgebra ℚ J) (z : Z) :
    evaluate (linearSatake (linearIwasawaExponents hp) a) z = sectionSum emb a z := by
  unfold evaluate linearSatake
  rw [Finsupp.sum_sum_index (fun b => zero_mul (linearMonomial b z))
    (fun b x y => add_mul x y (linearMonomial b z)), sectionSum]
  apply Finsupp.sum_congr
  intro q _
  rw [Finsupp.sum_single_index (zero_mul _), prod_sphericalSection_eq_monomial emb hp z q, mul_assoc]

omit [IsTotallyComplex K] in
private theorem evaluate_linearWeylAct (P : Exponents K (r + 1) p →₀ ℂ)
    (z : Z) (s : W → Equiv.Perm (Fin (r + 1))) :
    evaluate (P.mapDomain (linearWeylAct s)) z = evaluate P (fun w => z w ∘ s w) := by
  unfold evaluate
  rw [Finsupp.sum_mapDomain_index (fun b => zero_mul (linearMonomial b z))
    (fun b x y => add_mul x y (linearMonomial b z))]
  apply Finsupp.sum_congr
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  refine Fintype.prod_equiv (s w).symm _ _ fun k => ?_
  change (z w k : ℂ) ^ b w ((s w).symm k) =
    (z w (s w ((s w).symm k)) : ℂ) ^ b w ((s w).symm k)
  rw [Equiv.apply_symm_apply]

private theorem linearSatake_weylInvariant_succ (emb : PlaceEmbeddings K p)
    (hp : IsUnramifiedAt vₚ K) (a : LevelHeckeAlgebra ℚ J) (s : W → Equiv.Perm (Fin (r + 1))) :
    (linearSatake (linearIwasawaExponents hp) a).mapDomain (linearWeylAct s) =
      linearSatake (linearIwasawaExponents hp) a := by
  apply evaluate_injective
  funext z
  rw [evaluate_linearWeylAct, evaluate_linearSatake emb hp, evaluate_linearSatake emb hp,
    sectionSum_reindex emb a z s]

end Completion

section Chart

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
  [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {p n : ℕ} [Fact p.Prime] {σ : SecondKindInvolution E K A}
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

/-- The normalized rational linear Satake transform is invariant under independent coordinate
permutations at each place above `p`. -/
theorem linearSatake_weylInvariant (C : GeometricChart c θ)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K)
    (a : LevelHeckeAlgebra ℚ (linearLevel K n p))
    (s : FinitePlacesAbove K (rationalPrimePlace p) → Equiv.Perm (Fin n)) :
    (linearSatake (linearIwasawaExponents hp) a).mapDomain (linearWeylAct s) =
      linearSatake (linearIwasawaExponents hp) a := by
  cases n with
  | zero =>
    have hs : (⇑(linearWeylAct s) : Exponents K 0 p → Exponents K 0 p) = id := by
      funext b w k
      exact Fin.elim0 k
    rw [hs, Finsupp.mapDomain_id]
  | succ r =>
    exact linearSatake_weylInvariant_succ
      ⟨placeLabelAlgHom C (Nat.succ_pos r), placeLabelAlgHom_mem_iff C (Nat.succ_pos r)⟩ hp a s

end Chart

end Langlands.Shimura.UnitaryFundamentalLemma
