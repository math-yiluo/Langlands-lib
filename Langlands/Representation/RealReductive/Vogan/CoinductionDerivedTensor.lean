import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Langlands.Representation.RealReductive.Vogan.CoinductionTensor
import Mathlib.RingTheory.Flat.Basic

/-! # The finite tensor identity for derived coinduction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v u' v' w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

namespace ModuleRep

private theorem tensorAdjunction_precomp [IsTopologicalGroup K]
    {X Y I F : ModuleRep.{u, v, w} P} [FiniteDimensional ℂ F.Space]
    (i : X.Space →ₗ[ℂ] Y.Space) (g : Y.Space →ₗ[ℂ] I.Space ⊗[ℂ] F.Space) :
    tensorAdjunction X I F (g.comp i) =
      (tensorAdjunction Y I F g).comp (i.rTensor (Module.Dual ℂ F.Space)) := by
  apply TensorProduct.ext'
  intro x ℓ
  simp only [tensorAdjunction_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul]

theorem IsInjective.tensorProduct [IsTopologicalGroup K] {I : ModuleRep.{u, v, w} P}
    (hI : I.IsInjective) (F : ModuleRep.{u, v, w} P) [FiniteDimensional ℂ F.Space]
    (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1)
    (hInv : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a)) :
    (I.tensorProduct F hOne).IsInjective := by
  intro X Y i f hi hiInj hf
  let D := F.finiteDual hInv
  obtain ⟨g, hg, hgf⟩ := hI (X.tensorProduct D hOne) (Y.tensorProduct D hOne) (i.rTensor D.Space)
    (tensorAdjunction X I F f) (tensorProduct_intertwines hi)
    (Module.Flat.rTensor_preserves_injective_linearMap i hiInj)
    ((pairModuleTensorAdjunction K L P X I F hOne hInv f).mp hf)
  let g' := (tensorAdjunction Y I F).symm g
  have hg' : tensorAdjunction Y I F g' = g := Equiv.apply_symm_apply _ _
  refine ⟨g', (pairModuleTensorAdjunction K L P Y I F hOne hInv g').mpr (hg' ▸ hg), ?_⟩
  apply (tensorAdjunction X I F).injective
  rw [tensorAdjunction_precomp, hg']
  exact hgf

end ModuleRep

namespace ModuleCochainComplex

/-- Tensor every term and differential with a fixed pair module. -/
abbrev tensorProduct (J : ModuleCochainComplex.{u, v, w} P)
    (F : ModuleRep.{u, v, w} P) (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1) :
    ModuleCochainComplex.{u, v, w} P where
  term n := (J.term n).tensorProduct F hOne
  d n := (J.d n).rTensor F.Space
  d_intertwines n := ModuleRep.tensorProduct_intertwines (J.d_intertwines n)
  d_comp_d n := by rw [← LinearMap.rTensor_comp, J.d_comp_d, LinearMap.rTensor_zero]

theorem IsInjectiveResolution.tensorProduct [IsTopologicalGroup K]
    {I : ModuleCochainComplex.{u, v, w} P} {V : ModuleRep.{u, v, w} P}
    (h : I.IsInjectiveResolution V) (F : ModuleRep.{u, v, w} P) [FiniteDimensional ℂ F.Space]
    (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1)
    (hInv : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a)) :
    (I.tensorProduct F hOne).IsInjectiveResolution (V.tensorProduct F hOne) := by
  obtain ⟨hI, f, hf, hfInj, hfRange, hExact⟩ := h
  exact ⟨fun n => (hI n).tensorProduct F hOne hInv,
    f.rTensor F.Space, ModuleRep.tensorProduct_intertwines hf,
    Module.Flat.rTensor_preserves_injective_linearMap f hfInj,
    (LinearMap.exact_iff.mp (Module.Flat.rTensor_exact F.Space (LinearMap.exact_iff.mpr hfRange.symm))).symm,
    fun n => (LinearMap.exact_iff.mp
      (Module.Flat.rTensor_exact F.Space (LinearMap.exact_iff.mpr (hExact n).symm))).symm⟩

theorem IsRightAdjointComplex.tensorProduct [IsTopologicalGroup K] [IsTopologicalGroup K']
    {i : P.RelativePairHom Q} {I : ModuleCochainComplex.{u, v, w} P}
    {J : ModuleCochainComplex.{u', v', w} Q} (h : I.IsRightAdjointComplex i J)
    (hi : i.IsGeometric) (F : ModuleRep.{u', v', w} Q) [FiniteDimensional ℂ F.Space]
    (hOneP : ∀ γ a, P.IsTangent γ a → γ 0 = 1)
    (hOneQ : ∀ γ a, Q.IsTangent γ a → γ 0 = 1)
    (hInvP : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a))
    (hInvQ : ∀ γ a, Q.IsTangent γ a → Q.IsTangent (fun t => (γ t)⁻¹) (-a)) :
    (I.tensorProduct (F.restrictAlong i hi) hOneP).IsRightAdjointComplex i
      (J.tensorProduct F hOneQ) := by
  obtain ⟨c, hc, hcomm⟩ := h
  refine ⟨fun n => (c n).rTensor F.Space, fun n => ?_, fun n => ?_⟩
  · exact coinductionTensor K L K' L' P Q i (I.term n) (J.term n) F (c n)
      hOneP hOneQ hInvP hInvQ (hc n)
  · change ((c (n + 1)).rTensor F.Space).comp ((J.d n).rTensor F.Space) =
      ((I.d n).rTensor F.Space).comp ((c n).rTensor F.Space)
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, hcomm]

private def boundaryArrow (J : ModuleCochainComplex.{u, v, w} P) :
    (n : ℕ) → (J.term (n - 1)).Space →ₗ[ℂ] (J.term n).Space
  | 0 => 0
  | n + 1 => J.d n

private theorem boundaryArrow_range (J : ModuleCochainComplex.{u, v, w} P) (n : ℕ) :
    LinearMap.range (J.boundaryArrow n) = J.boundaries n := by
  cases n with
  | zero => simp [boundaryArrow, boundaries]
  | succ n => rfl

private theorem boundaryArrow_mem_cycles (J : ModuleCochainComplex.{u, v, w} P) (n : ℕ)
    (x : (J.term (n - 1)).Space) : J.boundaryArrow n x ∈ LinearMap.ker (J.d n) := by
  cases n with
  | zero => simp [boundaryArrow]
  | succ n => exact LinearMap.congr_fun (J.d_comp_d n) x

private theorem boundaryArrow_tensor (J : ModuleCochainComplex.{u, v, w} P) (n : ℕ)
    (F : ModuleRep.{u, v, w} P) (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1) :
    (J.boundaryArrow n).rTensor F.Space = (J.tensorProduct F hOne).boundaryArrow n := by
  cases n with
  | zero => simp [boundaryArrow]
  | succ n => rfl

/-- Tensoring with a pair module commutes with the cohomology of a complex.
Flatness is used for exactness of tensoring on the underlying complex vector spaces. -/
theorem IsCohomology.tensorProduct {J : ModuleCochainComplex.{u, v, w} P} {n : ℕ}
    {H : ModuleRep.{u, v, w} P} (h : J.IsCohomology n H)
    (F : ModuleRep.{u, v, w} P) (hOne : ∀ γ a, P.IsTangent γ a → γ 0 = 1) :
    (J.tensorProduct F hOne).IsCohomology n (H.tensorProduct F hOne) := by
  obtain ⟨p, hpSurj, hpKer, hpK, hpL⟩ := h
  let J' := J.tensorProduct F hOne
  let Z := ModuleRep.kerModule (J.d_intertwines n)
  let Z' := ModuleRep.kerModule (J'.d_intertwines n)
  let ι := (LinearMap.ker (J.d n)).subtype
  let ιF := ι.rTensor F.Space
  have hι : Function.Injective ιF :=
    Module.Flat.rTensor_preserves_injective_linearMap ι Subtype.val_injective
  have hιRange : LinearMap.range ιF = LinearMap.ker (J'.d n) :=
    (LinearMap.exact_iff.mp
      (Module.Flat.rTensor_exact F.Space (LinearMap.exact_subtype_ker_map (J.d n)))).symm
  let e : (Z.tensorProduct F hOne).Space ≃ₗ[ℂ] Z'.Space :=
    LinearEquiv.ofBijective (ιF.codRestrict _ (fun z => hιRange ▸ LinearMap.mem_range_self ιF z))
      ⟨fun _ _ hxy => hι (congrArg Subtype.val hxy), fun z => by
        have hz : z.val ∈ LinearMap.range ιF := hιRange.symm ▸ z.property
        obtain ⟨y, hy⟩ := hz
        exact ⟨y, Subtype.ext hy⟩⟩
  have hιPair : (Z.tensorProduct F hOne).Intertwines (J'.term n) ιF :=
    ModuleRep.tensorProduct_intertwines (ModuleRep.kerModule_inclusion (J.d_intertwines n))
  have he : (Z.tensorProduct F hOne).Intertwines Z' e.toLinearMap :=
    ⟨fun k x => Subtype.ext (hιPair.1 k x), fun a x => Subtype.ext (hιPair.2 a x)⟩
  have hpPair : Z.Intertwines H p := by
    constructor
    · intro k x
      obtain ⟨_, hx⟩ := hpK k x
      exact hx
    · intro a x
      obtain ⟨_, hx⟩ := hpL a x
      exact hx
  have hpTensor := ModuleRep.tensorProduct_intertwines (F := F) (hOne := hOne) hpPair
  let p' := (p.rTensor F.Space).comp e.symm.toLinearMap
  have hp' (z : (Z.tensorProduct F hOne).Space) : p' (e z) = p.rTensor F.Space z := by
    simp [p']
  let b := J.boundaryArrow n
  let bZ : (J.term (n - 1)).Space →ₗ[ℂ] Z.Space := b.codRestrict _ (J.boundaryArrow_mem_cycles n)
  have hb : ι.comp bZ = b := rfl
  have hbZRange : LinearMap.range bZ = LinearMap.ker p := by
    rw [hpKer, ← J.boundaryArrow_range n]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  have hbZFRange : LinearMap.range (bZ.rTensor F.Space) = LinearMap.ker (p.rTensor F.Space) :=
    (LinearMap.exact_iff.mp (Module.Flat.rTensor_exact F.Space (LinearMap.exact_iff.mpr hbZRange.symm))).symm
  have hbF : ιF.comp (bZ.rTensor F.Space) = b.rTensor F.Space := by
    rw [← LinearMap.rTensor_comp, hb]
  refine ⟨p', (LinearMap.rTensor_surjective F.Space hpSurj).comp e.symm.surjective, ?_, ?_, ?_⟩
  · ext z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [LinearMap.mem_ker, hp', ← LinearMap.mem_ker, ← hbZFRange]
    change x ∈ LinearMap.range (bZ.rTensor F.Space) ↔ (e x).val ∈ J'.boundaries n
    rw [← J'.boundaryArrow_range n, ← J.boundaryArrow_tensor n F hOne, ← hbF]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hι hy⟩
  · intro k z
    obtain ⟨x, rfl⟩ := e.surjective z
    refine ⟨(Z'.groupAction k (e x)).property, ?_⟩
    change p' (Z'.groupAction k (e x)) = (H.tensorProduct F hOne).groupAction k (p' (e x))
    have hk : e ((Z.tensorProduct F hOne).groupAction k x) = Z'.groupAction k (e x) := he.1 k x
    rw [← hk, hp', hp']
    exact hpTensor.1 k x
  · intro a z
    obtain ⟨x, rfl⟩ := e.surjective z
    refine ⟨(Z'.lieAction a (e x)).property, ?_⟩
    change p' (Z'.lieAction a (e x)) = (H.tensorProduct F hOne).lieAction a (p' (e x))
    have ha : e ((Z.tensorProduct F hOne).lieAction a x) = Z'.lieAction a (e x) := he.2 a x
    rw [← ha, hp', hp']
    exact hpTensor.2 a x

end ModuleCochainComplex

/-- Tensoring with a finite-dimensional pair module commutes with derived
coinduction, with the finite factor restricted on the source pair. -/
def CoinductionDerivedTensorStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (K' : Type u') [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K']
    (L' : Type v') [LieRing L'] [LieAlgebra ℂ L']
    (P : HarishChandraPair K L) (Q : HarishChandraPair K' L')
    (i : P.RelativePairHom Q) (hi : i.IsGeometric) (n : ℕ)
    (W : ModuleRep.{u, v, w} P) (H : ModuleRep.{u', v', w} Q)
    (F : ModuleRep.{u', v', w} Q) [FiniteDimensional ℂ F.Space]
    (hOneP : ∀ γ a, P.IsTangent γ a → γ 0 = 1)
    (hOneQ : ∀ γ a, Q.IsTangent γ a → γ 0 = 1)
    (_hInvP : ∀ γ a, P.IsTangent γ a → P.IsTangent (fun t => (γ t)⁻¹) (-a))
    (_hInvQ : ∀ γ a, Q.IsTangent γ a → Q.IsTangent (fun t => (γ t)⁻¹) (-a)),
    IsDerivedRightAdjointValue i n W H →
      IsDerivedRightAdjointValue i n (W.tensorProduct (F.restrictAlong i hi) hOneP)
        (H.tensorProduct F hOneQ)

theorem coinductionDerivedTensor : CoinductionDerivedTensorStatement.{u, v, u', v', w} := by
  intro K _ _ _ L _ _ K' _ _ _ L' _ _ P Q i hi n W H F _ hOneP hOneQ hInvP hInvQ h
  obtain ⟨I, J, hI, hJ, hH⟩ := h
  exact ⟨I.tensorProduct (F.restrictAlong i hi) hOneP, J.tensorProduct F hOneQ,
    hI.tensorProduct (F.restrictAlong i hi) hOneP hInvP, hJ.tensorProduct hi F hOneP hOneQ hInvP hInvQ,
    hH.tensorProduct F hOneQ⟩

#check CoinductionDerivedTensorStatement

end Langlands.Archimedean.HarishChandraPair
