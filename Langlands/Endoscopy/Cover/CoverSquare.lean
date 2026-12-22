import Langlands.Endoscopy.Cover.CompactPushout

/-! # Pushout and pullback squares for covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t

section
variable {K A S B E G : Type*} [CommGroup K] [Group A] [Group S] [CommGroup B]
  [Group E] [Group G] (D : GroupExtension K A S) (R : GroupExtension B E G)

/-- Compatibility of the three vertical homomorphisms of an extension diagram. -/
def Over (p : K →* B) (d : S →* G) (z : A →* E) : Prop :=
  (∀ k, z (D.inl k) = R.inl (p k)) ∧ ∀ x, R.rightHom (z x) = d (D.rightHom x)

variable [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace A]

/-- The map from an extension with the same kernel realizes it as a topological
pullback. The prescribed coordinates determine the isomorphism uniquely. -/
def CartesianCover (C : GroupExtension B A S) (d : S →* G) (z : A →* E) : Prop :=
  Over C R (MonoidHom.id B) d z ∧ ∃ e : A ≃ₜ* Pullback R.rightHom d,
    (∀ x, (e x).val.1 = z x) ∧ ∀ x, (e x).val.2 = C.rightHom x

end

/-- Change the source kernel along its map to the target kernel. The resulting
lift to the target cover identifies this pushout with the pullback. -/
def CoverSquareStatement : Prop :=
  ∀ (K : Type u) (A : Type v) (S : Type w) (B : Type r) (E : Type s) (G : Type t)
    [CommGroup K] [Group A] [Group S] [CommGroup B] [Group E] [Group G]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace S]
    [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup E]
    [T2Space A] [T2Space S] [T2Space B] [T2Space E]
    [CompactSpace K] [CompactSpace B] [LocallyCompactSpace A]
    (D : GroupExtension K A S) (R : GroupExtension B E G)
    (hc : D.inl.range ≤ Subgroup.center A) (_ : R.inl.range ≤ Subgroup.center E)
    (_ : TopologicalGroup.IsSES D.inl D.rightHom) (_ : TopologicalGroup.IsSES R.inl R.rightHom)
    (p : K →ₜ* B) (d : S →* G) (z : A →ₜ* E), Over D R p.toMonoidHom d z.toMonoidHom →
    ∃! g : CentralPushout D hc (kernelToCenter p) →ₜ* E,
      CartesianCover R (changeKernel D hc p) d g.toMonoidHom ∧
      ∀ x, g (changeKernelMap D hc p x) = z x

end Langlands.Endoscopy.Cover
