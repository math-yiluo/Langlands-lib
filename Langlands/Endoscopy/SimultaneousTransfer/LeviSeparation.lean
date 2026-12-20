import Langlands.Endoscopy.SimultaneousTransfer.SourceRestriction
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Dynamic.CentralizerRestriction
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Absolute.RegularCocharacterDescent
import Langlands.GroupScheme.Dynamic.UnipotentSolvable
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Rational.DynamicLeviParabolicCorrespondenceProof
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit
import Langlands.GroupScheme.Rational.GeometricBorelMinimalParabolic
import Langlands.GroupScheme.Absolute.ParabolicBorelFactorization
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Mathlib.Topology.Baire.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Detection of Levi orbital classes on the ambient-regular locus -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
namespace LeviPerturbation
open GeneralLinear
universe u
section Matrix
variable {K : Type u} [Field K] {I : Type} [Fintype I] [DecidableEq I]

private theorem avoidPow (m : ℕ) (hm : 0 < m) (a : K) :
    ∀ᶠ t : Kˣ in cofinite, (t : K) ^ m ≠ a := by
  classical
  apply eventually_cofinite.mpr
  refine ((Polynomial.nthRoots m a).toFinset.finite_toSet.preimage
    ((show Function.Injective (Units.val : Kˣ → K) from Units.val_injective).injOn)).subset ?_
  intro t ht
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hm).mpr (not_not.mp ht))

private theorem avoidZpow (d : ℤ) (hd : d ≠ 0) (a : K) :
    ∀ᶠ t : Kˣ in cofinite, ((t ^ d : Kˣ) : K) ≠ a := by
  cases d with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (fun e => hd (by rw [e]; rfl))
    simpa using avoidPow n hn a
  | negSucc n =>
    have h := (inv_injective (G := Kˣ)).tendsto_cofinite.eventually (avoidPow (n+1) (by omega) a)
    simpa [zpow_negSucc, inv_pow] using h

private def piece (e : I → ℤ) (d : ℤ) (X : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if e i - e j = d then X i j else 0

omit [DecidableEq I] in
private theorem piece_left (e : I → ℤ) (d : ℤ) (A X : Matrix I I K)
    (h : ∀ i j, e i ≠ e j → A i j = 0) :
    piece e d (A * X) = A * piece e d X := by
  ext i j
  simp only [piece, Matrix.of_apply, Matrix.mul_apply]
  split_ifs with hij
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : e i = e k
    · rw [ite_eq_left (hk ▸ hij)]
    · rw [h _ _ hk, zero_mul, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : e i = e k
    · rw [ite_eq_right (by rw [← hk]; exact hij), mul_zero]
    · rw [h _ _ hk, zero_mul]

omit [DecidableEq I] in
private theorem piece_right (e : I → ℤ) (d : ℤ) (A X : Matrix I I K)
    (h : ∀ i j, e i ≠ e j → A i j = 0) :
    piece e d (X * A) = piece e d X * A := by
  ext i j
  simp only [piece, Matrix.of_apply, Matrix.mul_apply]
  split_ifs with hij
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : e k = e j
    · rw [ite_eq_left (by rw [hk]; exact hij)]
    · rw [h _ _ hk, mul_zero, mul_zero]
  · symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : e k = e j
    · rw [ite_eq_right (by rw [hk]; exact hij), zero_mul]
    · rw [h _ _ hk, mul_zero]

private theorem diagEntry (e : I → ℤ) (t : Kˣ) (X : GL I K) (i j : I) :
    (↑(MulAut.conj (diagonalUnits K e t) X) : Matrix I I K) i j =
      ((t ^ (e i - e j) : Kˣ) : K) * X i j := by
  rw [MulAut.conj_apply, diagonalUnits_conj_apply, zpow_sub, inv_zpow, Units.val_mul]
  ring

/-- Off-diagonal weight pieces would supply an eigenvalue in a finite exceptional set. -/
private theorem genericBlock (e : I → ℤ) (H : GL I K)
    (hH : H ∈ blockLeviSubgroup K e) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ t : Kˣ in cofinite, ∀ X : GL I K,
      MulAut.conj H X = MulAut.conj (diagonalUnits K e (t ^ m)) X →
      X ∈ blockLeviSubgroup K e := by
  let A : Module.End K (Matrix I I K) := (LinearMap.mulRight K (↑H⁻¹ : Matrix I I K)).comp
    (LinearMap.mulLeft K (↑H : Matrix I I K))
  have good : ∀ᶠ t : Kˣ in cofinite, ∀ i j, e i ≠ e j →
      ¬ A.HasEigenvalue (((t ^ m) ^ (e i - e j) : Kˣ) : K) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : e i = e j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd : (m : ℤ) * (e i - e j) ≠ 0 := mul_ne_zero (by omega) (sub_ne_zero.mpr hij)
    let : Finite {a // A.HasEigenvalue a} := A.finite_hasEigenvalue
    have h : ∀ᶠ t : Kˣ in cofinite, ∀ a : {a // A.HasEigenvalue a},
        ((t ^ ((m : ℤ) * (e i - e j)) : Kˣ) : K) ≠ a.val :=
      eventually_all.mpr fun a => avoidZpow _ hd a.val
    filter_upwards [h] with t ht _ he
    exact ht ⟨_, he⟩ (by rw [zpow_mul, zpow_natCast])
  filter_upwards [good] with t ht X hX i j hij
  by_contra hn
  apply ht i j hij
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := piece e (e i - e j) X)
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    change (↑H : Matrix I I K) * piece _ _ _ * (↑H⁻¹ : Matrix I I K) = _
    rw [← piece_left _ _ _ _ hH, ← piece_right _ _ _ _ ((blockLeviSubgroup K e).inv_mem hH)]
    change piece e (e i - e j) (↑(MulAut.conj H X) : Matrix I I K) = _
    rw [hX]
    ext k l
    simp only [piece, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, diagEntry]
    split_ifs with hkl
    · rw [hkl]
    · rw [mul_zero]
  · intro h
    exact hn (by simpa [piece] using congrArg (fun M : Matrix I I K => M i j) h)

end Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem innerPerturbation {A : Type u} [Group A] (f : A →* A) (p : A) (m : ℕ) :
    ∃ c, ∀ x, (fun y => MulAut.conj p (f y))^[m] x = MulAut.conj c (f^[m] x) := by
  induction m with
  | zero => exact ⟨1, fun x => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨p * f c, fun x => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc]
    rw [MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_rev]
    simp only [mul_assoc]

private theorem iterateConj {A : Type u} [Group A] (f : A →* A) {a x : A}
    (ha : f a = a) (hx : f x = MulAut.conj a x) (m : ℕ) :
    f^[m] x = MulAut.conj (a ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, MulAut.conj_apply, map_mul, map_mul, map_inv,
      map_pow, ha, hx, pow_succ]
    simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
local notation "𝕊" => Spec (CommRingCat.of F)
set_option quotPrecheck false in
local notation "𝕋" => (Gm 𝕊).toGrp
local notation "bF" => toAlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF
local notation "Ω" => AlgebraicClosure F
local notation "oK" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
set_option quotPrecheck false in
local notation "pt" => (Over.map bF).obj oK

private def act (τ : G ≅ G) : (pt ⟶ G.X) →* (pt ⟶ G.X) :=
  ((yonedaGrp.map τ.hom).app (Opposite.op pt)).hom

private theorem innerPower (α : G ≅ G) (hα : FiniteGeometricOuterOrder α) (p : rationalPoints G) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : pt ⟶ G.X, ∀ x, (act (adjointAt α p))^[m] x = MulAut.conj g x := by
  obtain ⟨m, hm, h, hh⟩ := hα
  let E := baseChangePointsEquiv bF G oK
  let B := (BC).mapIso α
  have he : ∀ n (x : oK ⟶ ((BC).obj G).X),
      (act α)^[n] (E x) = E (x ≫ ((fun e => e ≪≫ B)^[n] (Iso.refl _)).hom.hom.hom) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Iso.trans_hom,
        Grp.comp_hom_hom, ← Category.assoc]
      exact (baseChangePointsEquiv_comp bF α.hom oK _).symm
  have hak (x : pt ⟶ G.X) : (act α)^[m] x = MulAut.conj (E (((BC).obj G).constantPoint h oK)) x := by
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [he, show (fun e => e ≪≫ B)^[m] (Iso.refl _) = _ from hh,
      comp_innerIso_hom, map_mul, map_mul, map_inv, MulAut.conj_apply]
  have eq : ⇑(act (adjointAt α p)) = fun y => MulAut.conj (G.constantPoint p pt) (act α y) := by
    funext y
    change y ≫ (α.hom ≫ (G.innerIso p).hom).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
    rfl
  obtain ⟨c, hc⟩ := innerPerturbation (act α) (G.constantPoint p pt) m
  refine ⟨m, hm, c * E (((BC).obj G).constantPoint h oK), fun x => ?_⟩
  rw [eq, hc, hak, map_mul]
  rfl

private def geomUnit (t : rationalPoints 𝕋) : Ωˣ :=
  Gm.affinePointsEquiv (pt).hom (constantPoint 𝕋 t pt)

private theorem geomUnit_inj : Function.Injective (geomUnit (F := F)) := by
  intro t s h
  have eq := (Gm.affinePointsEquiv (pt).hom).injective h
  have : Epi bF := Flat.epi_of_flat_of_surjective _
  apply Over.OverMorphism.ext
  apply (cancel_epi bF).mp
  have e := congrArg Over.Hom.left eq
  change (𝟙 _ ≫ bF) ≫ t.left = (𝟙 _ ≫ bF) ≫ s.left at e
  simpa using e

private def matrixAt {N : ℕ} (ρ : G ⟶ groupScheme (Fin N) (CommRingCat.of F)) :
    (pt ⟶ G.X) →* GL (Fin N) Ω :=
  (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom).comp
    ((pointsEquiv (Fin N) _ pt).toMonoidHom.comp ((yonedaGrp.map ρ).app (Opposite.op pt)).hom)

private theorem matrixAt_cochar {N : ℕ} (ρ : G ⟶ groupScheme (Fin N) (CommRingCat.of F))
    (χ : 𝕋 ⟶ G) (e : Fin N → ℤ) (he : χ ≫ ρ = diagonalCocharacter _ _ e)
    (t : pt ⟶ (𝕋).X) : matrixAt ρ (t ≫ χ.hom.hom) =
      diagonalUnits Ω e (Gm.affinePointsEquiv (pt).hom t) := by
  change Matrix.GeneralLinearGroup.map _ (pointsEquiv _ _ _ ((t ≫ χ.hom.hom) ≫ ρ.hom.hom)) = _
  rw [Category.assoc, ← Grp.comp_hom_hom, he, pointsEquiv_diagonalCocharacter, map_diagonalUnits]
  rfl

private theorem blockOfFixed [CharZero F] {N : ℕ}
    (ρ : G ⟶ groupScheme (Fin N) (CommRingCat.of F))
    (χ : 𝕋 ⟶ G) (e : Fin N → ℤ) (he : χ ≫ ρ = diagonalCocharacter _ _ e)
    (g : pt ⟶ G.X) (hg : ∀ t : pt ⟶ (𝕋).X,
      MulAut.conj g (t ≫ χ.hom.hom) = t ≫ χ.hom.hom) :
    matrixAt ρ g ∈ blockLeviSubgroup Ω e := by
  intro i j hij
  let unitsNat : ℕ → Ωˣ := fun n => Units.mk0 (n.succ : Ω) (by exact_mod_cast Nat.succ_ne_zero n)
  have : Infinite Ωˣ := Infinite.of_injective unitsNat (by
    intro a b h
    exact Nat.succ.inj (Nat.cast_injective (R := Ω) (congrArg Units.val h)))
  obtain ⟨u, hu⟩ := (avoidZpow (e i - e j) (sub_ne_zero.mpr hij) (1 : Ω)).exists
  obtain ⟨t, rfl⟩ := (Gm.affinePointsEquiv (pt).hom).surjective u
  have eq := congrArg (matrixAt ρ) (hg t)
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, matrixAt_cochar ρ χ e he] at eq
  have eq' := (mul_inv_eq_iff_eq_mul.mp eq).symm
  have hconj := mul_inv_eq_iff_eq_mul.mpr eq'
  have h := congrArg (fun X : GL (Fin N) Ω => (X : Matrix _ _ Ω) i j) hconj
  change (↑(MulAut.conj (diagonalUnits Ω e _) (matrixAt ρ g)) : Matrix _ _ Ω) i j = _ at h
  rw [diagEntry] at h
  by_contra hn
  exact hu (mul_right_cancel₀ hn (h.trans (one_mul _).symm))

private theorem act_translate (α : G ≅ G) (p : rationalPoints G) (χ : 𝕋 ⟶ G)
    (t : rationalPoints 𝕋) (x : pt ⟶ G.X)
    (hx : x ≫ (adjointAt α (rationalPoints.map χ t * p)).hom.hom.hom = x) :
    act (adjointAt α p) x = MulAut.conj (constantPoint 𝕋 t⁻¹ pt ≫ χ.hom.hom) x := by
  rw [constantPoint_comp, show (t⁻¹ ≫ χ.hom.hom) = (rationalPoints.map χ t)⁻¹ from
    map_inv (rationalPoints.map χ) t, constantPoint_inv]
  apply (MulAut.conj (G.constantPoint (rationalPoints.map χ t) pt)).injective
  rw [map_inv, MulAut.apply_inv_self]
  rw [adjointAt, Iso.trans_hom, innerIso_mul_hom, ← Category.assoc,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom] at hx
  exact hx

/-- A centralizer bound on all tests, obtained from geometric points by smoothness. -/
private theorem genericFixed [CharZero F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (hα : FiniteGeometricOuterOrder α) (p : rationalPoints G)
    (χ : 𝕋 ⟶ G) (hχ : χ ≫ (adjointAt α p).hom = χ)
    (i : M ⟶ G) (hi : IsClosedSubgroup i) (hM : (Dynamic.centralizer χ).IsRepresentedBy i) :
    ∀ᶠ t : rationalPoints 𝕋 in cofinite,
      endomorphismFixedSubgroup (adjointAt α (rationalPoints.map χ t * p)).hom ≤
        SubgroupFunctor.range i := by
  classical
  obtain ⟨m, hm, g, hg⟩ := innerPower α hα p
  obtain ⟨N, ρ₀, hρ₀⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  obtain ⟨c, e, hce⟩ := exists_matrix_innerIso_comp_eq_diagonalCocharacter (χ ≫ ρ₀)
  let C := innerIso (groupScheme (Fin N) (CommRingCat.of F)) (baseOfMatrix (CommRingCat.of F) c)
  let ρ := ρ₀ ≫ C.hom
  have hρ : IsClosedSubgroup ρ := hρ₀.comp_iso C
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have he : χ ≫ ρ = diagonalCocharacter _ _ e := by simpa only [Category.assoc] using hce
  have fix (s : pt ⟶ (𝕋).X) : act (adjointAt α p) (s ≫ χ.hom.hom) = s ≫ χ.hom.hom :=
    (range_le_endomorphismFixedSubgroup_iff _ _).mpr hχ pt (SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩)
  have hb := blockOfFixed ρ χ e he g (fun s => by
    rw [← hg, Function.iterate_fixed (fix s)])
  filter_upwards [(geomUnit_inj.comp inv_injective).tendsto_cofinite.eventually
    (genericBlock e (matrixAt ρ g) hb m hm)] with t ht
  obtain ⟨Z, j, hj, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable
    (adjointAt α (rationalPoints.map χ t * p)).hom
  have : IsClosedImmersion j.hom.hom.left := hc
  have : Smooth Z.X.hom := affineCartierSmooth F Z hc.isAffineHom (by
    rw [← Over.w j.hom.hom]; infer_instance)
  rw [← hj.2]
  apply range_le_of_algebraicClosurePoints j i hi
  intro z
  let x := z ≫ j.hom.hom
  have hx : x ∈ (endomorphismFixedSubgroup (adjointAt α (rationalPoints.map χ t * p)).hom).carrier pt :=
    hj.2 ▸ (show x ∈ (SubgroupFunctor.range j).carrier pt from SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩)
  have eq := (hg x).symm.trans (iterateConj _ (fix (constantPoint 𝕋 t⁻¹ pt))
    (act_translate α p χ t x hx) m)
  have hm' := congrArg (matrixAt ρ) eq
  rw [MulAut.conj_apply, MulAut.conj_apply] at hm'
  simp only [map_mul, map_inv, map_pow, matrixAt_cochar ρ χ e he] at hm'
  have hblock : matrixAt ρ x ∈ blockLeviSubgroup Ω e := by
    apply ht
    rw [map_pow]
    exact hm'
  rw [hM.2, ← Dynamic.mem_centralizer_comp_iff ρ χ x, he,
    centralizer_diagonalCocharacter, mem_blockLevi]
  intro a b hab
  exact ΓSpecIso_injective_apply_eq_zero (hblock a b hab)

private theorem inv_square {H : GroupScheme 𝕊} {i : H ⟶ G} {σM : H ≅ H} {τ : G ≅ G}
    (h : σM.hom ≫ i = i ≫ τ.hom) : σM.inv ≫ i = i ≫ τ.inv := by
  rw [← cancel_mono τ.hom, Category.assoc, ← h, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem mapsRange {P U : GroupScheme 𝕊} (l : M ⟶ P) (r : U ⟶ P) (i : P ⟶ G)
    [IsIso (subgroupMultiplication l r)] {σM : M ≅ M} {σU : U ≅ U} {τ : G ≅ G}
    (hl : σM.hom ≫ l ≫ i = (l ≫ i) ≫ τ.hom) (hr : σU.hom ≫ r ≫ i = (r ≫ i) ≫ τ.hom)
    {T : Over 𝕊} {x : T ⟶ G.X} (hx : x ∈ (SubgroupFunctor.range i).carrier T) :
    x ≫ τ.hom.hom.hom ∈ (SubgroupFunctor.range i).carrier T := by
  obtain ⟨p, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  let y := leviComponent l r p
  let z := radicalComponent l r p
  refine SubgroupFunctor.mem_range.mpr ⟨((y ≫ σM.hom.hom.hom) ≫ l.hom.hom) *
    ((z ≫ σU.hom.hom.hom) ≫ r.hom.hom), ?_⟩
  have hp : (y ≫ l.hom.hom) * (z ≫ r.hom.hom) = p := leviComponent_mul_radicalComponent l r p
  rw [← hp]
  simp only [MonObj.mul_comp, Category.assoc, ← Grp.comp_hom_hom, hl, hr]

private theorem sameParabolic {P U : GroupScheme 𝕊} (l : M ⟶ P) (r : U ⟶ P) (i : P ⟶ G)
    [IsIso (subgroupMultiplication l r)] {σM : M ≅ M} {σU : U ≅ U} {τ : G ≅ G}
    (hl : σM.hom ≫ l ≫ i = (l ≫ i) ≫ τ.hom) (hr : σU.hom ≫ r ≫ i = (r ≫ i) ≫ τ.hom)
    (χ : 𝕋 ⟶ G) (hP : SubgroupFunctor.range i = Dynamic.parabolic χ) :
    SubgroupFunctor.range i = Dynamic.parabolic (χ ≫ τ.hom) := by
  apply le_antisymm
  · intro T x hx
    have hy := mapsRange l r i (σM := σM.symm) (σU := σU.symm) (τ := τ.symm)
      (inv_square hl) (inv_square hr) hx
    rw [hP] at hy
    have h := Dynamic.parabolic_le_comap χ τ.hom T hy
    change (x ≫ τ.inv.hom.hom) ≫ τ.hom.hom.hom ∈ (Dynamic.parabolic (χ ≫ τ.hom)).carrier T at h
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using h
  · intro T x hx
    have h := Dynamic.parabolic_le_comap (χ ≫ τ.hom) τ.inv T hx
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hP] at h
    have hy := mapsRange l r i hl hr (x := x ≫ τ.inv.hom.hom) h
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using hy

private theorem periodic (β : M ≅ M) (hb : FiniteGeometricOuterOrder β)
    (ψ : 𝕋 ⟶ M) (hψ : IsCentral ψ) :
    ∃ k : ℕ, 0 < k ∧ (fun f => f ≫ β.hom)^[k] ψ = ψ := by
  obtain ⟨k, hk, t, ht⟩ := hb
  refine ⟨k, hk, ?_⟩
  apply (BC).map_injective
  have eq (n : ℕ) : (BC).map ((fun f => f ≫ β.hom)^[n] ψ) = (BC).map ψ ≫
      ((fun e => e ≪≫ (BC).mapIso β)^[n] (Iso.refl _)).hom := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Functor.map_comp, ih, Iso.trans_hom, Category.assoc]; rfl
  rw [eq, show (fun e => e ≪≫ (BC).mapIso β)^[k] (Iso.refl _) = _ from ht]
  exact (hψ.baseChange bF).comp_innerIso_hom t

open CommGroupScheme in
private theorem sum_shift {A : CommGroupScheme 𝕊} (a : A.toGrp ⟶ M) (β : M ≅ M)
    (ν : ℕ → cocharacterLattice A)
    (h : ∀ n, groupHom (ν n) ≫ a ≫ β.hom = groupHom (ν (n+1)) ≫ a) (k : ℕ) :
    groupHom (∑ n ∈ Finset.range k, ν n) ≫ a ≫ β.hom =
      groupHom (∑ n ∈ Finset.range k, ν (n+1)) ≫ a := by
  apply GroupScheme.hom_ext_points
  intro T x
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Grp.comp_hom_hom,
      ← Category.assoc, comp_groupHom_zero, MonObj.one_comp]
  | succ k ih =>
    have hk := congrArg (fun f : 𝕋 ⟶ M => x ≫ f.hom.hom) (h k)
    simp only [Finset.sum_range_succ, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_add, MonObj.mul_comp] at ih hk ⊢
    rw [ih, hk]

private theorem sum_parabolic {A : CommGroupScheme 𝕊} (i : A.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hA : IsSplitTorus A.toGrp) (ν : ℕ → cocharacterLattice A)
    (P : SubgroupFunctor G)
    (h : ∀ n, P = Dynamic.parabolic (CommGroupScheme.groupHom (ν n) ≫ i))
    (k : ℕ) (hk : 0 < k) :
    P = Dynamic.parabolic (CommGroupScheme.groupHom (∑ n ∈ Finset.range k, ν n) ≫ i) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have crit := RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected hA i
  rw [h 0]
  apply le_antisymm
  · apply (crit _ _).mpr
    intro c hc hz
    rw [map_sum]
    exact Finset.sum_nonneg fun n _ => (crit (ν 0) (ν n)).mp (by rw [← h, ← h]) c hc hz
  · apply (crit _ _).mpr
    intro c hc hz
    rw [map_sum] at hz
    by_contra hn
    exact (not_lt_of_ge hz) (Finset.sum_neg (fun n _ => lt_of_not_ge fun he =>
      hn ((crit (ν n) (ν 0)).mp (by rw [← h, ← h]) c hc he)) (Finset.nonempty_range_iff.mpr hk.ne'))

open scoped PointInstances
section Coordinates
variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)

open CommGroupScheme in
/-- Sum one full orbit of a presenting central cocharacter in a split component. -/
private theorem invariantCocharacter :
    ∃ ψ : 𝕋 ⟶ M, IsCentral ψ ∧ ψ ≫ β.hom = ψ ∧
      (Dynamic.parabolic (ψ ≫ L.levi ≫ L.incl)).IsRepresentedBy L.incl := by
  classical
  have : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  have : IsIso (subgroupMultiplication L.levi L.radical) := L.decomposition
  have hm := L.parabolic.isClosedSubgroup.mono_overHom
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G L.reductive L.P L.incl
    L.parabolic.isClosedSubgroup).mp L.parabolic
  obtain ⟨ψ, hψ, hp⟩ := L.rational.exists_centralCocharacter_of_dynamicParabolic
    L.reductive χ ⟨hm, hχ⟩
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M L.rational.isConnectedReductive).1
  let f : ℕ → (𝕋 ⟶ M) := fun n => (fun u => u ≫ β.hom)^[n] ψ
  have fs (n : ℕ) : f (n+1) = f n ≫ β.hom := Function.iterate_succ_apply' _ _ _
  have hc (n : ℕ) : IsCentral (f n) := by
    induction n with
    | zero => exact hψ
    | succ n ih => rw [fs]; exact ih.comp_iso β
  have hf (n : ℕ) : ∃ v : cocharacterLattice A, groupHom v ≫ a = f n := by
    obtain ⟨v, hv⟩ := ha.exists_factor isSplitTorus_gm (hc n)
    exact ⟨Additive.ofMul v, hv⟩
  choose ν hν using hf
  have step (n : ℕ) : groupHom (ν n) ≫ a ≫ β.hom = groupHom (ν (n+1)) ≫ a := by
    rw [← Category.assoc, hν, hν, fs]
  obtain ⟨k, hk, hper⟩ := periodic β L.leviOrder ψ hψ
  have he : ν k = ν 0 := by
    have : Mono a.hom.hom := ha.1.1.2.mono_overHom
    have hv : groupHom (ν k) ≫ a = groupHom (ν 0) ≫ a := by rw [hν, hν]; exact hper
    apply CommGroupScheme.hom_ext_points
    intro T x
    rw [← cancel_mono a.hom.hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, hv]
  have hsum : (∑ n ∈ Finset.range k, ν (n+1)) = ∑ n ∈ Finset.range k, ν n := by
    apply add_right_cancel (b := ν 0)
    rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, he]
  refine ⟨groupHom (∑ n ∈ Finset.range k, ν n) ≫ a, ha.1.2.comp _, ?_, hm, ?_⟩
  · rw [Category.assoc, sum_shift a β ν step k, hsum]
  · have hs := L.square 1
    rw [L.origin, map_one, one_mul] at hs
    have hp' (n : ℕ) : SubgroupFunctor.range L.incl = Dynamic.parabolic (f n ≫ L.levi ≫ L.incl) := by
      induction n with
      | zero => exact hp.2
      | succ n ih =>
        rw [fs, Category.assoc, L.twist, ← Category.assoc]
        exact sameParabolic L.levi L.radical L.incl L.twist hs _ ih
    rw [Category.assoc]
    apply sum_parabolic (a ≫ L.levi ≫ L.incl) L.reductive ha.1.1.1 ν _ _ k hk
    intro n
    rw [← Category.assoc, hν]
    exact hp' n

private theorem leviSquare (y : rationalPoints M) :
    (adjointAt β y).hom ≫ L.levi ≫ L.incl =
      (L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j y)).hom := by
  rw [L.origin, L.points, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, innerIso_hom_comp, ← Category.assoc, L.twist, innerIso_mul_hom]
  simp only [adjointAt, Iso.trans_hom, Category.assoc]
  rfl

private theorem leviClosed : IsClosedSubgroup (L.levi ≫ L.incl) :=
  L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup

end Coordinates

section Borel
variable {B U : GroupScheme (Spec (CommRingCat.of F))}

/-- The product of a Levi Borel with the dynamic unipotent subgroup is a Borel. -/
private theorem borelExtension [IsAlgClosed F] (hG : IsConnectedReductive G)
    (χ : 𝕋 ⟶ G) (j : M ⟶ G) (hj : (Dynamic.centralizer χ).IsRepresentedBy j)
    (hc : IsClosedSubgroup j) (b : B ⟶ M) (hb : IsBorelSubgroup b) :
    ∃ (C : GroupScheme 𝕊) (c : C ⟶ G), IsBorelSubgroup c ∧
      SubgroupFunctor.range c = Dynamic.extendFromCentralizer χ j hj (SubgroupFunctor.range b) := by
  have hg : IsGeometricBorelSubgroup b := ⟨hb,
    IsBorelSubgroup.baseChange_of_bijective _ IsAlgClosed.algebraMap_bijective_of_isIntegral hb⟩
  have hm := hg.isMinimalParabolicFunctor
  obtain ⟨e, he, -⟩ := dynamicLeviParabolicCorrespondence F G hG χ M j hc hj
  let D : ParabolicFunctor M := ⟨SubgroupFunctor.range b, hm.1⟩
  obtain ⟨P, i, hi, hP⟩ := (e D).property.1
  obtain ⟨C, c, f, hC, hf⟩ := hi.exists_isBorelSubgroup_factor
  have hle : SubgroupFunctor.range c ≤ (e D).val := hP ▸ SubgroupFunctor.range_le_of_factor f hf
  have hgc : IsGeometricBorelSubgroup c := ⟨hC,
    IsBorelSubgroup.baseChange_of_bijective _ IsAlgClosed.algebraMap_bijective_of_isIntegral hC⟩
  let E : ParabolicFunctorBelow (Dynamic.parabolic χ) :=
    ⟨SubgroupFunctor.range c, hgc.isMinimalParabolicFunctor.1, hle.trans (e D).property.2⟩
  have hED : e.symm E ≤ D := e.symm_apply_le.mpr hle
  have eq : e.symm E = D := Subtype.ext (hm.2 _ (e.symm E).property hED)
  exact ⟨C, c, hC, (congrArg Subtype.val (e.symm_apply_eq.mp eq)).trans (he D)⟩

private theorem mapsExtension (χ : 𝕋 ⟶ G) (j : M ⟶ G)
    (hj : (Dynamic.centralizer χ).IsRepresentedBy j) (b : B ⟶ M) (r : U ⟶ G)
    (hr : SubgroupFunctor.range r = Dynamic.unipotent χ)
    {σ : B ≅ B} {υ : U ≅ U} {τ : G ≅ G}
    (hs : σ.hom ≫ b ≫ j = (b ≫ j) ≫ τ.hom) (hu : υ.hom ≫ r = r ≫ τ.hom)
    {T : Over 𝕊} {x : T ⟶ G.X}
    (hx : x ∈ (Dynamic.extendFromCentralizer χ j hj (SubgroupFunctor.range b)).carrier T) :
    x ≫ τ.hom.hom.hom ∈ (Dynamic.extendFromCentralizer χ j hj (SubgroupFunctor.range b)).carrier T := by
  rw [Dynamic.mem_extendFromCentralizer, ← hr] at hx ⊢
  obtain ⟨l, hl, u, hun, rfl⟩ := hx
  obtain ⟨m, rfl⟩ := SubgroupFunctor.mem_range.mp hl
  obtain ⟨n, rfl⟩ := SubgroupFunctor.mem_range.mp hun
  refine ⟨_, SubgroupFunctor.mem_range.mpr ⟨m ≫ σ.hom.hom.hom, rfl⟩, _,
    SubgroupFunctor.mem_range.mpr ⟨n ≫ υ.hom.hom.hom, rfl⟩, ?_⟩
  simp only [MonObj.mul_comp, Category.assoc, ← Grp.comp_hom_hom, hs, hu]

private theorem extendPair [IsAlgClosed F] (hG : IsConnectedReductive G) (hM : IsConnectedReductive M)
    (χ : 𝕋 ⟶ G) (j : M ⟶ G) (hj : (Dynamic.centralizer χ).IsRepresentedBy j)
    (hc : IsClosedSubgroup j) (r : U ⟶ G) (hr : SubgroupFunctor.range r = Dynamic.unipotent χ)
    {T : CommGroupScheme 𝕊} (b : B ⟶ M) (t : T.toGrp ⟶ M) (hb : IsBorelPair b t)
    {σ : B ≅ B} {υ : U ≅ U} {τ : G ≅ G}
    (hs : σ.hom ≫ b ≫ j = (b ≫ j) ≫ τ.hom) (hu : υ.hom ≫ r = r ≫ τ.hom) :
    ∃ (C : GroupScheme 𝕊) (c : C ⟶ G) (d : C ≅ C), IsBorelPair c (t ≫ j) ∧
      c ≫ τ.hom = d.hom ≫ c := by
  obtain ⟨C, c, hC, he⟩ := borelExtension hG χ j hj hc b hb.1
  have ht : IsMaximalTorus (t ≫ j) := hb.2.1.comp_torusCentralizer hM χ j
    (by rw [torusCentralizer_gm_eq_dynamicCentralizer]; exact hj) hc
  have : Mono (t ≫ j).hom.hom := ht.2.1.mono_overHom
  have : Mono c.hom.hom := hC.isClosedSubgroup.mono_overHom
  have hle : SubgroupFunctor.range (t ≫ j) ≤ SubgroupFunctor.range c := by
    obtain ⟨f, hf⟩ := hb.2.2
    rw [he]
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply (Dynamic.mem_extendFromCentralizer _ _ _ _ _ _).mpr
    refine ⟨y ≫ t.hom.hom, SubgroupFunctor.range_le_of_factor f hf V
      (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩), 1, Subgroup.one_mem _, ?_⟩
    rw [mul_one, Category.assoc, Grp.comp_hom_hom]
  have hstable : SubgroupFunctor.range (c ≫ τ.hom) = SubgroupFunctor.range c := by
    apply le_antisymm
    · intro V x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      rw [he, Grp.comp_hom_hom, ← Category.assoc]
      apply mapsExtension χ j hj b r hr hs hu
      rw [← he]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    · intro V x hx
      rw [he] at hx
      have h := mapsExtension χ j hj b r hr (σ := σ.symm) (υ := υ.symm) (τ := τ.symm)
        (inv_square hs) (inv_square hu) hx
      rw [← he] at h
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp h
      refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
      rw [Grp.comp_hom_hom, ← Category.assoc, hy, Iso.symm_hom, Category.assoc,
        ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have h1 : (SubgroupFunctor.range c).IsRepresentedBy (c ≫ τ.hom) :=
    ⟨(hC.isClosedSubgroup.comp_iso τ).mono_overHom, hstable⟩
  have h2 : (SubgroupFunctor.range c).IsRepresentedBy c := ⟨inferInstance, rfl⟩
  exact ⟨C, c, h1.isoOfIsRepresentedBy h2,
    ⟨hC, ht, SubgroupFunctor.exists_factor_of_range_le hle⟩,
    (h1.isoOfIsRepresentedBy_hom_comp h2).symm⟩
end Borel

section Regularity
variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)

private theorem leviRepresents (χ : 𝕋 ⟶ M)
    (hp : (Dynamic.parabolic (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy L.incl) :
    (Dynamic.centralizer (χ ≫ L.levi ≫ L.incl)).IsRepresentedBy (L.levi ≫ L.incl) :=
  ⟨(leviClosed L).mono_overHom,
    (L.rational.centralizer_eq_of_dynamicParabolic L.reductive χ hp).symm⟩

private theorem ambientSemisimple (y : rationalPoints M) (hy : TwistedSemisimple β y) :
    TwistedSemisimple α (L.chart.j y) := by
  obtain ⟨ψ, -, -, hp⟩ := invariantCocharacter L
  let χ := ψ ≫ L.levi ≫ L.incl
  let j := (BC).map (L.levi ≫ L.incl)
  let r := (BC).map (L.radical ≫ L.incl)
  let κ := Dynamic.baseChangeCocharacter bF χ
  have hj : (Dynamic.centralizer κ).IsRepresentedBy j :=
    Dynamic.isRepresentedBy_centralizer_baseChange bF χ (leviRepresents L ψ hp)
  have hr : SubgroupFunctor.range r = Dynamic.unipotent κ := by
    unfold r
    rw [SubgroupFunctor.range_baseChangeHom,
      Dynamic.range_comp_radical_eq_unipotent_of_reductive L.reductive χ L.incl hp
        L.radical L.unipotent.1]
    exact (Dynamic.unipotent_baseChange bF χ).symm
  let τ := (BC).mapIso (adjointAt α (L.chart.j y))
  let tauM := (BC).mapIso (adjointAt β y)
  have hs : tauM.hom ≫ j = j ≫ τ.hom := by
    simpa only [j, τ, tauM, Functor.mapIso_hom, Functor.map_comp] using congrArg (BC).map (leviSquare L y)
  have hu : ((BC).mapIso (L.action y)).hom ≫ r = r ≫ τ.hom := by
    simpa only [r, τ, Functor.mapIso_hom, Functor.map_comp] using congrArg (BC).map (L.square y)
  obtain ⟨B, T, b, t, hb, e, d, he, hd⟩ := hy
  change b ≫ tauM.hom = e.hom ≫ b at he
  change t ≫ tauM.hom = d.hom ≫ t at hd
  have hs' : e.hom ≫ b ≫ j = (b ≫ j) ≫ τ.hom := by
    rw [← Category.assoc, ← he, Category.assoc, hs, Category.assoc]
  obtain ⟨C, c, q, hq, hc⟩ := extendPair (connectedReductiveFieldExtensionStatement F Ω G L.reductive)
    (connectedReductiveFieldExtensionStatement F Ω M L.rational.isConnectedReductive)
    κ j hj ((leviClosed L).baseChange bF) r hr b t hb hs' hu
  refine ⟨C, T, c, t ≫ j, hq, q, d, hc, ?_⟩
  change (t ≫ j) ≫ τ.hom = d.hom ≫ t ≫ j
  rw [Category.assoc, ← hs, ← Category.assoc, hd, Category.assoc]

private theorem ambientRegular (p : Regular β)
    (h : endomorphismFixedSubgroup (adjointAt α (L.chart.j p.val)).hom ≤
      SubgroupFunctor.range (L.levi ≫ L.incl)) : Nonempty (RegularModel α (L.chart.j p.val)) := by
  obtain ⟨m⟩ := p.property
  let j := L.levi ≫ L.incl
  have : Mono j.hom.hom := (leviClosed L).mono_overHom
  have : Mono m.i.hom.hom := m.represents.1
  let τ := adjointAt α (L.chart.j p.val)
  let tauM := adjointAt β p.val
  have he : tauM.hom ≫ j = j ≫ τ.hom := leviSquare L p.val
  have hj : (endomorphismFixedSubgroup τ.hom).IsRepresentedBy (m.i ≫ j) := by
    refine ⟨by rw [Grp.comp_hom_hom]; infer_instance, le_antisymm ?_ ?_⟩
    · apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
      have hm : m.i ≫ tauM.hom = m.i :=
        (range_le_endomorphismFixedSubgroup_iff _ _).mp m.represents.2.le
      rw [Category.assoc, ← he, ← Category.assoc, hm]
    · intro V x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp (h V hx)
      have hy : y ∈ (SubgroupFunctor.range m.i).carrier V := by
        rw [m.represents.2, mem_endomorphismFixedSubgroup]
        apply (cancel_mono j.hom.hom).mp
        change (y ≫ tauM.hom.hom.hom) ≫ j.hom.hom = _
        rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc]
        exact hx
      obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
      exact SubgroupFunctor.mem_range.mpr ⟨z, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  exact ⟨{ semisimple := ambientSemisimple L p.val m.semisimple
           Z := m.Z, i := m.i ≫ j, represents := hj
           commutative := m.commutative, torus := m.torus }⟩
end Regularity

private theorem centralAdjoint {β : M ≅ M} (y : rationalPoints M) (ψ : 𝕋 ⟶ M) (hc : IsCentral ψ)
    (t : rationalPoints 𝕋) : adjointAt β (rationalPoints.map ψ t * y) = adjointAt β y := by
  have he : (M.innerIso (rationalPoints.map ψ t)).hom = 𝟙 M := by
    apply hom_ext_points
    intro V x
    have hh := commute_of_mem_center (hc V (constantPoint 𝕋 t V)) x
    rw [constantPoint_comp] at hh
    change Commute (M.constantPoint (rationalPoints.map ψ t) V) x at hh
    rw [comp_innerIso_hom, hh.eq, mul_inv_cancel_right, Grp.id_hom_hom, Category.comp_id]
  apply Iso.ext
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, he, Category.comp_id]

private def translate {β : M ≅ M} (p : Regular β) (ψ : 𝕋 ⟶ M) (hc : IsCentral ψ)
    (t : rationalPoints 𝕋) : Regular β := by
  refine ⟨rationalPoints.map ψ t * p.val, ?_⟩
  obtain ⟨m⟩ := p.property
  refine ⟨{ semisimple := ?_, Z := m.Z, i := m.i, represents := ?_,
            commutative := m.commutative, torus := m.torus }⟩
  · unfold TwistedSemisimple
    rw [centralAdjoint p.val ψ hc]
    exact m.semisimple
  · rw [centralAdjoint p.val ψ hc]
    exact m.represents

/-- The translate remains regular in the Levi and generically becomes regular in the ambient group. -/
private theorem genericRegular [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
    [CharZero F] [LocallyOfFiniteType G.X.hom] {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)
    (p : Regular β) : ∃ (ψ : 𝕋 ⟶ M) (hc : IsCentral ψ),
      ∀ᶠ t : rationalPoints 𝕋 in cofinite, translate p ψ hc t ∈ L.regular := by
  obtain ⟨ψ, hc, he, hp⟩ := invariantCocharacter L
  let j := L.levi ≫ L.incl
  have : IsAffineHom G.X.hom := L.reductive.isAffineHom
  have hs : (ψ ≫ j) ≫ (adjointAt α (L.chart.j p.val)).hom = ψ ≫ j := by
    have hs' : ψ ≫ (adjointAt β p.val).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    unfold j
    rw [Category.assoc, ← leviSquare L p.val, ← Category.assoc, hs']
  refine ⟨ψ, hc, ?_⟩
  filter_upwards [genericFixed α L.finiteOrder (L.chart.j p.val) (ψ ≫ j) hs j
    (leviClosed L) (leviRepresents L ψ hp)] with t ht
  apply ambientRegular L
  have hj : L.chart.j (translate p ψ hc t).val = rationalPoints.map (ψ ≫ j) t * L.chart.j p.val := by
    change L.chart.j (rationalPoints.map ψ t * p.val) = _
    rw [L.origin, map_mul, L.origin, mul_assoc, L.points]
    change ((t ≫ ψ.hom.hom) ≫ j.hom.hom) * _ = (t ≫ (ψ ≫ j).hom.hom) * _
    rw [Category.assoc, Grp.comp_hom_hom ψ j]
  rwa [hj]

open HarmonicAnalysis QuotientIntegration
open scoped _root_.Topology NNReal
open TopologicalSpace

private theorem uniformTranslation {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : SchwartzBruhat H) :
    ∀ᶠ h in 𝓝 (1 : H), ∀ x, f (h * x) = f x := by
  have hs : ∀ᶠ h in 𝓝 (1 : H), ∀ x ∈ tsupport (f : H → ℂ), f (h * x) = f x := by
    have hK : IsCompact (tsupport (f : H → ℂ)) := f.hasCompactSupport
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have he := (f.locallyConstant.comp_continuous (continuous_fst.mul continuous_snd)).eventually_eq
      ((1 : H), x)
    have hx := (f.locallyConstant.comp_continuous continuous_snd).eventually_eq ((1 : H), x)
    filter_upwards [he, hx] with p h₁ h₂
    have h₃ : f (p.1 * p.2) = f x := by simpa using h₁
    exact h₃.trans h₂.symm
  have hi : Tendsto (fun h : H => h⁻¹) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : H)
  filter_upwards [hs, hi.eventually hs] with h hh hh' x
  by_cases hx : f x = 0
  · rw [hx]
    by_contra hy
    have he := hh' (h * x) (subset_tsupport _ hy)
    exact hy (by simpa [hx] using he.symm)
  exact hh x (subset_tsupport _ hx)

private theorem uncountableParameters [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : ¬ Countable (rationalPoints 𝕋) := by
  intro hc
  let φ : rationalPoints 𝕋 ≃* Fˣ := Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))
  have hu : Countable Fˣ := φ.surjective.countable
  have : Countable F := by
    apply Set.countable_univ_iff.mp
    apply ((Set.countable_range (Units.val : Fˣ → F)).insert 0).mono
    intro x _
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨Units.mk0 x hx, rfl⟩
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : F => {x})
    (fun _ => isClosed_singleton) (Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨z, rfl⟩)
  obtain ⟨y, hy⟩ := hx
  have hxy : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  subst y
  obtain ⟨w, hw⟩ := IsValuativeTopology.mem_nhds_iff'.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨v, hv, hv'⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := F)
  obtain ⟨z, hz⟩ := ValuativeRel.valuation_surjective (K := F) (w.val * v)
  have hw0 : 0 < w.val := zero_lt_iff.mpr w.ne_zero
  have hpos := mul_pos hw0 hv
  have hzx : z + x = x := hw (show ValuativeRel.valuation F (z + x - x) < w.val by
    rw [add_sub_cancel_right, hz]; exact mul_lt_of_lt_one_right hw0 hv')
  have hz' : z = 0 := add_right_cancel (hzx.trans (zero_add x).symm)
  rw [hz', map_zero] at hz
  exact hpos.ne hz

/-- Countably many translates of the preimage of an identity neighborhood cover the domain. -/
private theorem goodParameter {A H : Type u} [Group A] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] (hA : ¬ Countable A) (φ : A →* H)
    (f : SchwartzBruhat H) {P : A → Prop} (hP : ∀ᶠ t in cofinite, P t) :
    ∃ t, P t ∧ ∀ x, f (φ t * x) = f x := by
  classical
  by_contra! hbad
  let s : Set A := {t | ¬ P t}
  have hs : s.Finite := eventually_cofinite.mp hP
  have : Finite s := hs
  have : Nonempty (Set.range φ) := ⟨φ 1, 1, rfl⟩
  choose d hd using fun n : ℕ => (denseSeq (Set.range φ) n).property
  apply hA
  refine Function.Surjective.countable (f := fun a : ℕ × s => d a.1 * a.2.val) ?_
  intro t
  let e : Set.range φ := ⟨φ t, t, rfl⟩
  have ht : Tendsto (fun u : Set.range φ => u.val⁻¹ * φ t) (𝓝 e) (𝓝 (1 : H)) := by
    have hcont : Continuous (fun u : Set.range φ => u.val⁻¹ * φ t) :=
      continuous_subtype_val.inv.mul continuous_const
    simpa only [e, inv_mul_cancel] using hcont.tendsto e
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (Set.range φ)).mem_nhds (ht.eventually (uniformTranslation f))
  have h : (d n)⁻¹ * t ∈ s := by
    intro hp
    obtain ⟨x, hx⟩ := hbad _ hp
    rw [map_mul, map_inv, hd] at hx
    exact hx (hn x)
  exact ⟨⟨n, (d n)⁻¹ * t, h⟩, mul_inv_cancel_left _ _⟩

private theorem neutralEq {β : M ≅ M} {x y : rationalPoints M}
    (m : RegularModel β x) (n : RegularModel β y) (he : adjointAt β x = adjointAt β y) :
    neutralPoints m.i = neutralPoints n.i := by
  have hm : (endomorphismFixedSubgroup (adjointAt β y).hom).IsRepresentedBy m.i :=
    he ▸ m.represents
  let e := hm.identityComponentIso n.represents
  have h : e.hom ≫ identityComponentι n.Z ≫ n.i = identityComponentι m.Z ≫ m.i :=
    hm.identityComponentIso_hom_comp n.represents
  have h' : e.inv ≫ identityComponentι m.Z ≫ m.i = identityComponentι n.Z ≫ n.i := by
    rw [← h, Iso.inv_hom_id_assoc]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨rationalPoints.map e.hom z, by
      change (z ≫ e.hom.hom.hom) ≫ (identityComponentι n.Z ≫ n.i).hom.hom = _
      rw [Category.assoc, ← Grp.comp_hom_hom, h]; rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨rationalPoints.map e.inv z, by
      change (z ≫ e.inv.hom.hom) ≫ (identityComponentι m.Z ≫ m.i).hom.hom = _
      rw [Category.assoc, ← Grp.comp_hom_hom, h']; rfl⟩

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Vanishing transfers across choices of compatible quotient measures on the same orbits. -/
private theorem orbitalZero {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {dg : Measure H}
    (B : TwistedSpace H H) (ω : H →* ℂˣ) (f : H → ℂ) (x y : H)
    {C C' : Subgroup H} (hC : C ≤ B.centralizer x) (hC' : C' ≤ B.centralizer y)
    (m : OrbitMeasure dg C) (n : OrbitMeasure dg C') (he : C = C')
    (hf : ∀ g, f (B.conj g x) = f (B.conj g y))
    (h : (∫ q, weightedOrbit B y hC' ω f q ∂n.ν) = 0) :
    (∫ q, weightedOrbit B x hC ω f q ∂m.ν) = 0 := by
  classical
  subst C'
  have hw : weightedOrbit B x hC ω f = weightedOrbit B y hC' ω f := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ g => exact congrArg ((ω g : ℂ) * ·) (hf g)
    · rfl
  let : LocallyCompactSpace C := m.closed.locallyCompactSpace
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology (C : Set H))
  let b := Measure.haarScalarFactor n.dh m.dh
  have hs : n.dh = b • m.dh := Measure.isMulLeftInvariant_eq_smul n.dh m.dh
  have heq : m.ν = b • n.ν := by
    simpa only [one_smul] using (IsCompatible.smul_eq_smul m.closed m.compat n.compat
      (show dg = (1 : ℝ≥0) • dg from (one_smul _ _).symm) hs).symm
  rw [hw, heq, integral_smul_nnreal_measure, h, smul_zero]

section Analysis
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
  {β : M ≅ M} (D : Source β) (h : D.Converges)

private theorem normalizedZero (p q : Regular β) (he : adjointAt β p.val = adjointAt β q.val)
    (f : SchwartzBruhat (rationalPoints M))
    (hf : ∀ g, f ((rationalTwist β).conj g p.val) = f ((rationalTwist β).conj g q.val))
    (hz : D.normalized h q f = 0) : D.normalized h p f = 0 := by
  have hs : sqrtDiscriminant β p.val = sqrtDiscriminant β q.val := by
    unfold sqrtDiscriminant adjointDifferential
    rw [he]
  change sqrtDiscriminant β q.val * (∫ z, weightedOrbit (rationalTwist β) q.val (D.le q)
    D.ω f z ∂(D.neutral q).ν) = 0 at hz
  change sqrtDiscriminant β p.val * (∫ z, weightedOrbit (rationalTwist β) p.val (D.le p)
    D.ω f z ∂(D.neutral p).ν) = 0
  rw [hs]
  rcases mul_eq_zero.mp hz with hd | ho
  · rw [hd, zero_mul]
  · exact mul_eq_zero_of_right _ (orbitalZero (rationalTwist β) D.ω f p.val q.val (D.le p) (D.le q)
      (D.neutral p) (D.neutral q) (neutralEq (D.model p) (D.model q) he) hf ho)
end Analysis

end LeviPerturbation
open LeviPerturbation
open scoped PointInstances

/-- Ambient-regular values detect the orbital class on the Levi. -/
theorem leviSeparation : LeviSeparationStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ α β L D h f hf
  change f ∈ ⨅ p : Regular β, LinearMap.ker (D.normalized h p)
  rw [Submodule.mem_iInf]
  intro p
  change D.normalized h p f = 0
  obtain ⟨ψ, hc, hg⟩ := genericRegular L p
  obtain ⟨t, ht, hv⟩ := goodParameter uncountableParameters (rationalPoints.map ψ) f hg
  let q := translate p ψ hc t
  have he : adjointAt β p.val = adjointAt β q.val := (centralAdjoint p.val ψ hc t).symm
  refine normalizedZero D h p q he f (fun g => ?_) (hf ⟨q, ht⟩)
  let a := rationalPoints.map ψ t
  have ha : ∀ x, x * a = a * x := Subgroup.mem_center_iff.mp (hc.map_mem_center t)
  change f ((g⁻¹ * p.val) * rationalPoints.mapEquiv β g) =
    f ((g⁻¹ * (a * p.val)) * rationalPoints.mapEquiv β g)
  rw [← mul_assoc g⁻¹ a, ha, mul_assoc a, mul_assoc a]
  exact (hv _).symm

end Langlands.Endoscopy.SimultaneousTransfer
