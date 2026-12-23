import Langlands.Endoscopy.Cover.CompactPushout

/-! # Change from a discrete kernel to a compact kernel in the real comparison -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w r s

variable {K : Type u} {A : Type v} {G : Type w} {B : Type r} {E : Type s}
  [CommGroup K] [Group A] [Group G] [CommGroup B] [Group E]
  [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

/-- The comparison over the identity, with pushout descriptions both for the
compact kernel and for every finite-order character of that kernel. -/
def RealComparison (D : GroupExtension K A G) (hc : D.inl.range ≤ Subgroup.center A)
    (R : GroupExtension B E G) (hr : R.inl.range ≤ Subgroup.center E)
    (p : K →ₜ* B) (z : A →ₜ* E) : Prop :=
  Function.Injective z ∧ (∀ k, z (D.inl k) = R.inl (p k)) ∧
  (∀ a, R.rightHom (z a) = D.rightHom a) ∧ IsKernelPushout D hc p R z.toMonoidHom ∧
  ∀ (n : ℕ) [NeZero n] (χ : B →ₜ* rootsOfUnity n ℂ),
    IsKernelPushout D hc (χ.comp p) (finiteExtension R hr χ)
      ((toFinitePushout R hr χ).comp z.toMonoidHom)

/-- The topological pushout step of Kaletha §2.9. Compactness is needed only
on the target kernel. The source can have the discrete real kernel. -/
def RealPushoutStatement : Prop :=
  ∀ {U : Type u} {X : Type v} {S : Type w} {C : Type r} {Y : Type s}
    [CommGroup U] [Group X] [Group S] [CommGroup C] [Group Y]
    [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace C]
    [TopologicalSpace Y] [IsTopologicalGroup X] [IsTopologicalGroup C] [IsTopologicalGroup Y]
    [T2Space X] [T2Space S] [T2Space C] [T2Space Y] [CompactSpace C] [LocallyCompactSpace Y]
    (D : GroupExtension U X S) (hc : D.inl.range ≤ Subgroup.center X)
    (R : GroupExtension C Y S) (hr : R.inl.range ≤ Subgroup.center Y)
    (_ : TopologicalGroup.IsSES D.inl D.rightHom) (_ : TopologicalGroup.IsSES R.inl R.rightHom)
    (p : U →ₜ* C) (z : X →ₜ* Y), Function.Injective p →
    (∀ k, z (D.inl k) = R.inl (p k)) → (∀ x, R.rightHom (z x) = D.rightHom x) →
    RealComparison D hc R hr p z

end Langlands.Endoscopy.Cover
