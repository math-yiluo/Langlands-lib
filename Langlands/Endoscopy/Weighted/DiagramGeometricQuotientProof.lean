import Langlands.Endoscopy.Weighted.DiagramGeometricQuotient
import Langlands.GroupScheme.Absolute.CentralizerProductClosedness
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Derived.CocenterQuotientStructuralReduction
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.Geometry.Building.TorusFiltration.ZeroPlusProof

/-! # Integral cocharacters of the geometric quotient by a twisted difference -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

universe u

namespace DiagramGeometricQuotientProof

open private Langlands.Geometry.Building.surjective_of_surjective_rationalPoints from
  Langlands.Geometry.Building.TorusFiltration.ZeroPlusProof

section Split

variable {K : Type u} [Field K]
  {A C : CommGroupScheme (Spec (CommRingCat.of K))}

private abbrev pts (f : A ⟶ C) := rationalPoints.map (CommGroupScheme.groupHom f)

private theorem zero_of_points [Infinite K] (hA : IsSplitTorus A.toGrp)
    (hC : IsSplitTorus C.toGrp) {f : A ⟶ C} (hf : ∀ x, pts f x = 1) : f = 0 := by
  have : IsAffine C.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hC.isTorus
  apply Additive.toMul.injective
  apply Grp.hom_ext
  refine hA.hom_ext_kpoints fun x => ?_
  exact (hf x).trans (comp_groupHom_zero x).symm

/-- The pointwise kernel identity gives a surjection from the connected
source onto the actual scheme kernel. -/
private theorem lift [IsAlgClosed K] [CharZero K] (hA : IsSplitTorus A.toGrp)
    (hC : IsSplitTorus C.toGrp) (q : A ⟶ C) (d : A ⟶ A)
    (hs : Function.Surjective (pts q)) (hz : d ≫ q = 0)
    (hk : ∀ x, pts q x = 1 → ∃ y, x = pts d y) :
    Function.Surjective (fun x : cocharacterLattice A => x ≫ q) := by
  let f := CommGroupScheme.groupHom q
  have : IsAffineHom A.toGrp.X.hom := hA.isConnectedReductive.isAffineHom
  have : IsAffineHom C.toGrp.X.hom := hC.isConnectedReductive.isAffineHom
  have : Smooth A.toGrp.X.hom := hA.isConnectedReductive.smooth
  have : Smooth C.toGrp.X.hom := hC.isConnectedReductive.smooth
  have : ConnectedSpace A.toGrp.X.left := hA.connectedSpace
  have : Epi f := hA.isTorus.epi_of_surjective_hom hC.isTorus f
    (Langlands.Geometry.Building.surjective_of_surjective_rationalPoints f hs)
  have : IsAffineHom (kernel f).X.hom := by
    rw [← Over.w (kernelι f).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (kernel f).X.hom := by
    rw [← Over.w (kernelι f).hom.hom]
    infer_instance
  have : Smooth (kernel f).X.hom := affineCartierSmooth K _ inferInstance inferInstance
  let j := CommGroupScheme.kernelLift q d hz
  have hj : Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom j)) := by
    intro t
    obtain ⟨x, hx⟩ := hk (t ≫ (kernelι f).hom.hom) (kernelPointsEquiv f _ t).property
    refine ⟨x, ?_⟩
    apply (cancel_mono (kernelι f).hom.hom).mp
    change (x ≫ (CommGroupScheme.groupHom j).hom.hom) ≫
      (CommGroupScheme.groupHom (CommGroupScheme.kernelι q)).hom.hom = _
    rw [← comp_groupHom_comp, show j ≫ CommGroupScheme.kernelι q = d from
      CommGroupScheme.kernelLift_ι q d hz]
    exact hx.symm
  have hu := Langlands.Geometry.Building.surjective_of_surjective_rationalPoints
    (CommGroupScheme.groupHom j) hj
  have : ConnectedSpace (kernel f).X.left :=
    Function.Surjective.connectedSpace hu.surj (CommGroupScheme.groupHom j).hom.hom.left.continuous
  exact hA.cocharacter_surjective_of_smooth_connected_kernel hC q

/-- The norm and the difference give an integral decomposition of the
period multiple, even before taking cocharacters. -/
private theorem decomposition (a : A ⟶ A) (v : ℕ → (A ⟶ A)) (h₀ : v 0 = 𝟙 A)
    (h₁ : ∀ i, a ≫ v i = v (i + 1)) (h₂ : ∀ i, v i ≫ a = v (i + 1)) (n : ℕ) :
    ∃ N c : A ⟶ A, (𝟙 A - a) ≫ N = 𝟙 A - v n ∧ N ≫ (𝟙 A - a) = 𝟙 A - v n ∧
      N + c ≫ (𝟙 A - a) = n • 𝟙 A := by
  induction n with
  | zero => exact ⟨0, 0, by simp [h₀]⟩
  | succ i ih =>
    obtain ⟨N, c, hu, hv, hw⟩ := ih
    refine ⟨N + v i, c + N, ?_, ?_, ?_⟩
    · rw [Preadditive.comp_add, hu, Preadditive.sub_comp, Category.id_comp, h₁]
      abel
    · rw [Preadditive.add_comp, hv, Preadditive.comp_sub, Category.comp_id, h₂]
      abel
    · rw [Preadditive.add_comp, hv, succ_nsmul, ← hw]
      abel

/-- The norm annihilates the kernel because it annihilates the difference
on all geometric points. -/
private theorem period [Infinite K] (hA : IsSplitTorus A.toGrp)
    (q : A ⟶ C) (a N c : A ⟶ A) (n : ℕ)
    (hN : (𝟙 A - a) ≫ N = 0) (hc : N + c ≫ (𝟙 A - a) = n • 𝟙 A)
    (hk : ∀ x, pts q x = 1 → ∃ y, x = pts (𝟙 A - a) y)
    {x : cocharacterLattice A} (hx : x ≫ q = 0) :
    ∃ y : cocharacterLattice A, n • x = y - y ≫ a := by
  have h : x ≫ N = 0 := by
    apply zero_of_points isSplitTorus_gm hA
    intro t
    have ht : pts q (pts x t) = 1 := by
      change (t ≫ (CommGroupScheme.groupHom x).hom.hom) ≫ (CommGroupScheme.groupHom q).hom.hom = _
      rw [← comp_groupHom_comp, hx, comp_groupHom_zero]
    obtain ⟨z, hz⟩ := hk _ ht
    change t ≫ (CommGroupScheme.groupHom (x ≫ N)).hom.hom = _
    rw [comp_groupHom_comp]
    change pts N (pts x t) = _
    rw [hz]
    change (z ≫ (CommGroupScheme.groupHom (𝟙 A - a)).hom.hom) ≫
      (CommGroupScheme.groupHom N).hom.hom = _
    rw [← comp_groupHom_comp, hN, comp_groupHom_zero]
  refine ⟨x ≫ c, ?_⟩
  have he := congrArg (fun f : A ⟶ A => x ≫ f) hc
  rw [Preadditive.comp_add, h, zero_add, ← Category.assoc, Preadditive.comp_sub,
    Category.comp_id, Preadditive.comp_nsmul, Category.comp_id] at he
  exact he.symm

private theorem difference (a : A ⟶ A) (x : rationalPoints A.toGrp) :
    pts (𝟙 A - a) x = x * (pts a x)⁻¹ := by
  have h := (congrArg Additive.toMul ((evalPoint x).map_sub (𝟙 A) a)).trans
    (div_eq_mul_inv _ _)
  change pts (𝟙 A - a) x = (x ≫ 𝟙 A.X) * (pts a x)⁻¹ at h
  rwa [Category.comp_id] at h

private theorem exact_split [IsAlgClosed K] [CharZero K] (hA : IsSplitTorus A.toGrp)
    (hC : IsSplitTorus C.toGrp) (q : A ⟶ C) (a : A ⟶ A) (n : ℕ) (hn : 0 < n)
    (v : ℕ → (A ⟶ A)) (h₀ : v 0 = 𝟙 A) (h₁ : ∀ i, a ≫ v i = v (i + 1))
    (h₂ : ∀ i, v i ≫ a = v (i + 1)) (hv : v n = 𝟙 A)
    (hs : Function.Surjective (pts q))
    (hk : ∀ x, pts q x = 1 ↔ ∃ y, x = y * (pts a y)⁻¹) :
    Function.Surjective (fun x : cocharacterLattice A => x ≫ q) ∧
      (∀ x : cocharacterLattice A, x ≫ q = 0 ↔ ∃ y : cocharacterLattice A, n • x = y - y ≫ a) ∧
      (∀ x : cocharacterLattice A, x ≫ q = 0 ↔
        ∃ m : ℕ, 0 < m ∧ ∃ y : cocharacterLattice A, m • x = y - y ≫ a) := by
  have hz : (𝟙 A - a) ≫ q = 0 := by
    apply zero_of_points hA hC
    intro x
    change x ≫ (CommGroupScheme.groupHom ((𝟙 A - a) ≫ q)).hom.hom = 1
    rw [comp_groupHom_comp]
    exact (hk _).mpr ⟨x, difference a x⟩
  have him : ∀ x, pts q x = 1 → ∃ y, x = pts (𝟙 A - a) y := by
    intro x hx
    obtain ⟨y, hy⟩ := (hk x).mp hx
    exact ⟨y, hy.trans (difference a y).symm⟩
  obtain ⟨N, c, hN, _, hc⟩ := decomposition a v h₀ h₁ h₂ n
  rw [hv, sub_self] at hN
  have kill (x : cocharacterLattice A) (m : ℕ) (hm : 0 < m) (y : cocharacterLattice A)
      (h : m • x = y - y ≫ a) : x ≫ q = 0 := by
    have h' : m • x = y ≫ (𝟙 A - a) := by rw [Preadditive.comp_sub, Category.comp_id, h]
    have he : m • (x ≫ q) = 0 := by
      rw [← Preadditive.nsmul_comp, h', Category.assoc, hz, Limits.comp_zero]
    have := hC.torsionFree_cocharacterLattice
    change m • (x ≫ q : cocharacterLattice C) = 0 at he
    rw [← Nat.cast_smul_eq_nsmul ℤ] at he
    exact (smul_eq_zero_iff_right (by exact_mod_cast hm.ne')).mp he
  exact ⟨lift hA hC q _ hs hz him,
    fun x => ⟨period hA q a N c n hN hc him, fun ⟨y, hy⟩ => kill x n hn y hy⟩,
    fun x => ⟨fun h => ⟨n, hn, period hA q a N c n hN hc him h⟩,
      fun ⟨m, hm, y, hy⟩ => kill x m hm y hy⟩⟩

end Split

end DiagramGeometricQuotientProof

open DiagramGeometricQuotientProof in
/-- The period itself clears the difference between the integral image
of the twisted difference and its saturation. -/
theorem diagramGeometricQuotient : DiagramGeometricQuotientStatement.{u} := by
  intro F K _ _ _ _ _ T U hT hU α n hn hα q hq
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosure F K := IsSepClosure.of_isAlgClosure_of_perfectField F K
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let A := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
  let C := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U
  have hA : IsSplitTorus A.toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT
  have hC : IsSplitTorus C.toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure U hU
  let a : A ⟶ A := Additive.ofMul (B.map α.asIso.hom)
  let f : A ⟶ C := Additive.ofMul q
  let v : ℕ → (A ⟶ A) := fun i => Additive.ofMul (B.map (α ^ i).asIso.hom)
  have h₀ : v 0 = 𝟙 A := by
    unfold v
    rw [pow_zero]
    exact congrArg Additive.ofMul (B.map_id T.toGrp)
  have h₁ (i : ℕ) : a ≫ v i = v (i + 1) := by
    unfold v
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, B.map_comp]
    rfl
  have h₂ (i : ℕ) : v i ≫ a = v (i + 1) := by
    unfold v
    rw [pow_succ', Aut.mul_asIso, Iso.trans_hom, B.map_comp]
    rfl
  have hv : v n = 𝟙 A := by
    unfold v
    rw [hα]
    exact congrArg Additive.ofMul (B.map_id T.toGrp)
  let e : rationalPoints A.toGrp ≃* affinePoints T.toGrp (CommAlgCat.of F K) :=
    baseChangeCoeffEquiv F K T.toGrp
  let j : rationalPoints C.toGrp ≃* affinePoints U.toGrp (CommAlgCat.of F K) :=
    baseChangeCoeffEquiv F K U.toGrp
  have he (x : rationalPoints A.toGrp) : diagramExtensionPoints q (e x) = j (pts f x) :=
    congrArg (fun w => j (pts f w)) (e.symm_apply_apply x)
  have hu (x : rationalPoints A.toGrp) :
      affinePointsTarget T.toGrp α.asIso.hom (CommAlgCat.of F K) (e x) = e (pts a x) :=
    (baseChangeCoeffEquiv_map F K α.asIso.hom x).symm
  refine exact_split hA hC f a n hn v h₀ h₁ h₂ hv ?_ ?_
  · intro y
    obtain ⟨x, hx⟩ := hq.1 (j y)
    obtain ⟨u, rfl⟩ := e.surjective x
    exact ⟨u, j.injective ((he u).symm.trans hx)⟩
  · intro x
    have h := hq.2 (e x)
    rw [he, map_eq_one_iff j j.injective] at h
    rw [h]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := e.surjective z
      exact ⟨y, e.injective (by rw [map_mul, map_inv, ← hu, hz])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by rw [hu, map_mul, map_inv]⟩

end Langlands.Endoscopy.Weighted
