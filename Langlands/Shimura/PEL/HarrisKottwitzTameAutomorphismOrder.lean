import Langlands.AbelianScheme.PolarizedFiniteLevel.FieldPolarizedAutomorphismOrder
import Langlands.Shimura.PEL.HarrisKottwitzTameLatticePower

/-! # Finite order of tame-level automorphisms over algebraically closed fields -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s} {a : HarrisGeometricPoint S}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "G" => TameGroup D p

/-- A self-isomorphism preserving a tame orbit is right multiplication
by an element of the level in the coordinates of a representative frame. -/
theorem exists_tameCoordinate {W : TameLevel D p}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    (e : WithAwayLevel.Iso x x) (η : x.tuple.AwayFrame hAway compatibility a)
    (hη : x.level.orbit a = TameOrbit.mk W (fun v => η.1 v)) :
    ∃ w : W.subgroup, ∀ v : V,
      e.tupleIso.awayMap a (η.1 v) = η.1 (tameRegular w.val v) := by
  let := precomposition (D := D) (p := p) (x.tuple.AwayTate a)
  have he := e.orbit_eq a
  rw [hη, TameOrbit.postcomp_mk] at he
  obtain ⟨w, hw, hcomp⟩ := (RightOrbit.mk_eq_mk W.subgroup _ _).mp he.symm
  exact ⟨⟨w, hw⟩, fun v => congrFun hcomp v⟩

private def iterate (e : PrimeToPIso X X) : ℕ → PrimeToPIso X X
  | 0 => PrimeToPIso.refl X
  | k + 1 => e.trans (iterate e k)

private theorem iterate_iso (e : PrimeToPIso X X) (k : ℕ) :
    Aut.of (iterate e k).iso = (Aut.of e.iso) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ← ih]
    rfl

private theorem symm_awayMap_apply_awayMap (e : PrimeToPIso X X) (y : X.AwayTate a) :
    e.symm.awayMap a (e.awayMap a y) = y := by
  change ((e.symm.awayMap a).comp (e.awayMap a)) y = y
  rw [← PrimeToPIso.awayMap_trans]
  have he : (e.trans e.symm).iso.hom = (PrimeToPIso.refl X).iso.hom := e.iso.hom_inv_id
  simp only [PrimeToPIso.awayMap, he]
  exact LinearMap.congr_fun (PrimeToPIso.awayMap_refl a) y

private theorem symm_tameCoordinate (e : PrimeToPIso X X)
    (η : X.AwayFrame hAway compatibility a) (w : G)
    (he : ∀ v : V, e.awayMap a (η.1 v) = η.1 (tameRegular w v)) (v : V) :
    e.symm.awayMap a (η.1 v) = η.1 (tameRegular w⁻¹ v) := by
  have hv : e.awayMap a (η.1 (tameRegular w⁻¹ v)) = η.1 v := by
    rw [he, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  exact hv ▸ symm_awayMap_apply_awayMap e (η.1 (tameRegular w⁻¹ v))

private theorem iterate_tameCoordinate (e : PrimeToPIso X X)
    (η : X.AwayFrame hAway compatibility a) (w : G)
    (he : ∀ v : V, e.awayMap a (η.1 v) = η.1 (tameRegular w v)) (k : ℕ) (v : V) :
    (iterate e k).awayMap a (η.1 v) = η.1 (tameRegular (w ^ k) v) := by
  induction k generalizing v with
  | zero =>
    rw [iterate, PrimeToPIso.awayMap_refl, pow_zero, map_one]
    rfl
  | succ k ih =>
    simp only [iterate, PrimeToPIso.awayMap_trans, LinearMap.comp_apply, he, ih, pow_succ,
      map_mul, LinearEquiv.mul_apply]

private theorem pos_rational_scalar_clear {B B' : AbelianScheme S}
    (q : ℚ) (hq : 0 < q) (f g : B ⟶ B')
    (he : homToHom0 f = q • homToHom0 g) :
    ∃ m l : ℕ, 0 < m ∧ 0 < l ∧ m • f = l • g := by
  let m := q.den
  let l := q.num.natAbs
  have hnumpos := Rat.num_pos.mpr hq
  have hlcast : (l : ℤ) = q.num := Int.natAbs_of_nonneg hnumpos.le
  have hqmul : (m : ℚ) * q = (l : ℚ) := by
    have hc : (l : ℚ) = (q.num : ℚ) := by exact_mod_cast hlcast
    rw [hc, mul_comm, ← eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    exact q.num_div_den.symm
  refine ⟨m, l, q.den_pos, Int.natAbs_pos.mpr hnumpos.ne', ?_⟩
  apply Tate.ofHom_injective_of_multiplicationIsogeny
  change homToHom0 (m • f) = homToHom0 (l • g)
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    he, smul_smul, hqmul]

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {s₀ : Spec (.of Ω) ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X₀ : HarrisKottwitzPrimeLocalTuple Dat P s₀} {a₀ : HarrisGeometricPoint (Spec (.of Ω))}

private theorem isOfFinOrder_of_actual (e : PrimeToPIso X₀ X₀)
    (hq : 0 < PrimeLocalIntegers.toRat p e.scalar.val)
    (u : X₀.abelian ≅ X₀.abelian) (hu : homToHomP p u.hom = e.iso.hom) :
    IsOfFinOrder (Aut.of e.iso) := by
  obtain ⟨_, N, μ, _, hμ, hdegree, hN⟩ := X₀.isPolarization
  let W := X₀.dualWitness
  have htransportP : W.pullbackP P p W e.iso.hom (homToHomP p μ) =
      e.scalar.val • homToHomP p μ := by
    rw [← hN, DualWitness.pullbackP_smul, e.polarization_eq, smul_comm]
  rw [← hu, DualWitness.pullbackP, DualWitness.dualP_homToHomP,
    compP_homToHomP, compP_homToHomP] at htransportP
  have htransport₀ := congrArg (homPToHom0 p X₀.abelian (W.dual P)) htransportP
  rw [homPToHom0_smul, homPToHom0_homToHomP, homPToHom0_homToHomP] at htransport₀
  obtain ⟨m, l, hm, hl, htransport⟩ := pos_rational_scalar_clear _ hq _ _ htransport₀
  have hdim : 0 < Module.finrank ℚ E * n ^ 2 :=
    Nat.mul_pos Module.finrank_pos (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  have hfix := W.eq_of_pos_nsmul_transport P μ X₀.dimension hdim hdegree.1 u hm hl
    (by simpa only [Category.assoc] using htransport)
  have huFin := W.isOfFinOrder_of_polarization P μ X₀.dimension hdim hμ (Aut.of u) hfix
  let F : AbelianScheme (Spec (.of Ω)) ⥤ PrimeToPCategory p (Spec (.of Ω)) :=
    CoefficientExtension.inclusion (PrimeLocalIntegers p)
  let loc := Functor.mapAut X₀.abelian F
  have hloc : loc (Aut.of u) = Aut.of e.iso := Aut.ext (Iso.ext hu)
  exact hloc ▸ loc.isOfFinOrder huFin

/-- A localized automorphism with tame coordinates over an algebraically
closed field has finite order. A positive even power can be made integral
in both directions, and its positive polarization scalar is then one. -/
theorem isOfFinOrder_of_tameCoordinate (e : PrimeToPIso X₀ X₀)
    (η : X₀.AwayFrame hAway compatibility a₀) {W : TameLevel D p} (w : W.subgroup)
    (he : ∀ v : V, e.awayMap a₀ (η.1 v) = η.1 (tameRegular w.val v)) :
    IsOfFinOrder (Aut.of e.iso) := by
  obtain ⟨k, hk, hp, hm⟩ := exists_pow_preserving_awayLattice η w
  let r := iterate e k
  let u := r.trans r
  let g := w.val ^ k
  have hcoord (v : V) : u.awayMap a₀ (η.1 v) = η.1 (tameRegular (g * g) v) := by
    simp only [u, r, g, PrimeToPIso.awayMap_trans, LinearMap.comp_apply,
      iterate_tameCoordinate e η w.val he, map_mul, LinearEquiv.mul_apply]
  let T := Over.mk a₀.hom
  let ι := GroupScheme.Tate.toRational X₀.abelian.toGrp T (fun k => k.Coprime p)
  have hmaps : ∀ φ : HomP p X₀.abelian X₀.abelian, (φ = u.iso.hom ∨ φ = u.iso.inv) →
      ∀ y : GroupScheme.Tate.Away X₀.abelian.toGrp T p,
        ∃ z : GroupScheme.Tate.Away X₀.abelian.toGrp T p,
          Tate.rationalHomMap T (fun k => k.Coprime p) (homPToHom0 p _ _ φ) (ι y) = ι z := by
    intro φ hφ y
    obtain ⟨v, hv⟩ := η.1.surjective (ι y)
    have hyv : η.1 v ∈ Set.range ι := ⟨y, hv.symm⟩
    suffices h : Tate.rationalHomMap T (fun k => k.Coprime p)
        (homPToHom0 p _ _ φ) (ι y) ∈ Set.range ι by
      obtain ⟨z, hz⟩ := h
      exact ⟨z, hz.symm⟩
    rw [← hv]
    rcases hφ with rfl | rfl
    · change u.awayMap a₀ (η.1 v) ∈ Set.range ι
      rw [hcoord, map_mul, LinearEquiv.mul_apply]
      exact hp _ (hp _ hyv)
    · change u.symm.awayMap a₀ (η.1 v) ∈ Set.range ι
      rw [symm_tameCoordinate u η (g * g) hcoord, mul_inv_rev, map_mul, LinearEquiv.mul_apply]
      exact hm _ (hm _ hyv)
  obtain ⟨v, hv, -⟩ := Tate.exists_iso_eq_of_away_image p torsionFiniteEtale
    (awayIndex_isUnit s₀) a₀.hom u.iso hmaps
  let q := PrimeLocalIntegers.toRat p u.scalar.val
  have hq : 0 < q := by
    change 0 < PrimeLocalIntegers.toRat p ((r.scalar * r.scalar).val)
    rw [Units.val_mul, map_mul]
    exact mul_self_pos.mpr ((Units.map (PrimeLocalIntegers.toRat p).toMonoidHom r.scalar).ne_zero)
  have hf := isOfFinOrder_of_actual u hq v hv
  have hpower : Aut.of u.iso = (Aut.of e.iso) ^ (k + k) := by
    rw [pow_add, ← iterate_iso e k]
    rfl
  rw [hpower] at hf
  exact hf.of_pow (Nat.add_pos_left hk k).ne'

/-- Faithfulness of a frame sends a finite-order localized automorphism
to a finite-order element of the tame level. -/
theorem isOfFinOrder_tameCoordinate (e : PrimeToPIso X X)
    (η : X.AwayFrame hAway compatibility a) (w : G)
    (he : ∀ v : V, e.awayMap a (η.1 v) = η.1 (tameRegular w v))
    (hfin : IsOfFinOrder (Aut.of e.iso)) : IsOfFinOrder w := by
  obtain ⟨k, hk, heq⟩ := hfin.exists_pow_eq_one
  have hiso : (iterate e k).iso = (PrimeToPIso.refl X).iso := by
    exact congrArg Aut.asIso ((iterate_iso e k).trans heq)
  have hmap : (iterate e k).awayMap a = LinearMap.id := by
    unfold PrimeToPIso.awayMap
    rw [hiso]
    exact PrimeToPIso.awayMap_refl a
  have hval : ((w ^ k).unop.val.1 : V) = 1 := by
    have hh := iterate_tameCoordinate e η w he k 1
    rw [hmap, LinearMap.id_apply] at hh
    have h := η.1.injective hh
    change (1 : V) = 1 * ((w ^ k).unop.val.1 : V) at h
    simpa only [one_mul] using h.symm
  let : IsSimpleRing A := D.simple
  let : Module.Free ℚ R := Module.Free.of_divisionRing ℚ R
  let : Module.Flat ℚ R := Module.Flat.of_free
  have hinj : Function.Injective (algebraMap R V) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap ℚ A).injective
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, MulOpposite.unop_injective ?_⟩
  exact (D.rationalInvolution.baseChange R).underlyingUnit_injective hinj (Units.ext hval)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
