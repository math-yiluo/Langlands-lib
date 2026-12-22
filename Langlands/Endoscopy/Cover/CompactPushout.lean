import Langlands.Endoscopy.Cover.TorusSplitting
import Langlands.GroupTheory.ExtensionCentralPushoutKernel

/-! # Change of compact kernel and the indexed covering torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s

section Pushout
variable {K A T B E : Type*} [CommGroup K] [Group A] [Group T] [CommGroup B] [Group E]
  [TopologicalSpace K] [TopologicalSpace B] (D : GroupExtension K A T)
  (hc : D.inl.range ≤ Subgroup.center A) (p : K →ₜ* B)

/-- A kernel map into a commutative group takes values in its centre. -/
def kernelToCenter : K →* Subgroup.center B :=
  p.toMonoidHom.codRestrict _ fun k => Subgroup.mem_center_iff.mpr (fun b => mul_comm b (p k))

/-- Change of the compact kernel via the central pushout. -/
abbrev changeKernel := centralPushoutExtension D hc (kernelToCenter p)

/-- Map from the original covering group. -/
abbrev changeKernelMap := centralPushoutFromOld D hc (kernelToCenter p)

/-- An extension identified with the pushout over the base and under the new kernel. -/
def IsKernelPushout [TopologicalSpace A] [TopologicalSpace E] (R : GroupExtension B E T)
    (v : A →* E) : Prop :=
  ∃ e : CentralPushout D hc (kernelToCenter p) ≃ₜ* E,
    (∀ b, e ((changeKernel D hc p).inl b) = R.inl b) ∧
    (∀ a, e (changeKernelMap D hc p a) = v a) ∧
    ∀ x, R.rightHom (e x) = (changeKernel D hc p).rightHom x

end Pushout

section Torus
variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : Representation.IntertwiningMap τ ρ)
  {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
  {Y : Type w} [CommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
  (a : Y →* HyperCocycle f) {T : Type r} [CommGroup T] [TopologicalSpace T]
  (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)

/-- Dual of the map from indices to two-cocycles. -/
def familyKernelMap : PontryaginDual (TwoCocycle ρ) →ₜ* PontryaginDual Y :=
  PontryaginDual.map ⟨familyCocycle f a, continuous_of_discreteTopology⟩

/-- Retain the base point and precompose evaluation by forgetting the index. -/
def toFamily : UniversalTorusCover ρ q L hL →ₜ* FamilyCover f q a L hL where
  toFun x := ⟨(x.val.1,PontryaginDual.map
    ⟨pullbackFst (negativeDifferential ρ q) (familyCocycle f a), continuous_of_discreteTopology⟩
    x.val.2), fun k => x.property (forgetIndex f q a k)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    let z : FamilyPairs f q a →ₜ* BoundedPairs ρ q :=
      ⟨pullbackFst _ _, continuous_of_discreteTopology⟩
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      ((PontryaginDual.map z).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

end Torus

/-- The compact pushout theorem and its recognition by a map of exact rows. -/
def CompactPushoutAt : Prop :=
  ∀ (K : Type u) (A : Type v) (T : Type w) (B : Type r)
    [CommGroup K] [Group A] [Group T] [CommGroup B]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [CompactSpace K] [CompactSpace B] [LocallyCompactSpace A]
    (D : GroupExtension K A T) (hc : D.inl.range ≤ Subgroup.center A)
    (_ : TopologicalGroup.IsSES D.inl D.rightHom) (p : K →ₜ* B),
    let R := changeKernel D hc p
    let v := changeKernelMap D hc p
    IsTopologicalGroup (CentralPushout D hc (kernelToCenter p)) ∧
    T2Space (CentralPushout D hc (kernelToCenter p)) ∧
    LocallyCompactSpace (CentralPushout D hc (kernelToCenter p)) ∧
    R.inl.range ≤ Subgroup.center _ ∧ TopologicalGroup.IsSES R.inl R.rightHom ∧
    Continuous v ∧ (∀ k, v (D.inl k) = R.inl (p k)) ∧
    ∀ (E : Type s) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
      (S : GroupExtension B E T) (_ : S.inl.range ≤ Subgroup.center E)
      (_ : TopologicalGroup.IsSES S.inl S.rightHom) (z : A →ₜ* E),
      S.rightHom.comp z.toMonoidHom = D.rightHom →
      (∀ k, z (D.inl k) = S.inl (p k)) → IsKernelPushout D hc p S z.toMonoidHom

/-- The torus pushout immediately before Construction 2.3.1. -/
def IndexedPushoutAt : Prop :=
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap τ ρ)
    {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
    {Y : Type w} [CommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
    (a : Y →* HyperCocycle f) {T : Type r} [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] [LocallyCompactSpace T]
    (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q),
    IsKernelPushout (universalTorusExtension ρ q L hL hd) (universalTorusCentral ρ q L hL hd)
      (familyKernelMap f a) (familyExtension f q a L hL hd) (toFamily f q a L hL).toMonoidHom

/-- Compact change of kernel and the comparison with the evaluation construction. -/
def CompactPushoutStatement : Prop := CompactPushoutAt.{u,v,w,r,s} ∧ IndexedPushoutAt.{u,v,w,r}

end Langlands.Endoscopy.Cover
