import Langlands.Endoscopy.Cover.CoverSquare

/-! # Descent of a lift from an auxiliary torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t m n l

/-- The two maps from the auxiliary cover agree on a lift of each element of
    the kernel of the base quotient, after identifying the two copies of `B`. -/
def AgreeOverKernel {K A R B Y S X G : Type*} [CommGroup K] [Group A] [Group R]
    [CommGroup B] [Group Y] [Group S] [Group X] [Group G]
    (D : GroupExtension K A R) (T : GroupExtension B Y S) (E : GroupExtension B X G)
    (q : R →* S) (a : A →* Y) (b : A →* X) : Prop :=
  ∀ z, q z = 1 → ∃ x k, D.rightHom x = z ∧ a x = T.inl k ∧ b x = E.inl k

/-- Descent along an open quotient of the base. The two auxiliary maps need
    only induce the same kernel homomorphism, which can fail to be surjective. -/
def TorusDescentAt : Prop :=
  ∀ (K : Type u) (A : Type v) (R : Type w) (B : Type r) (Y : Type s) (S : Type t)
    (X : Type m) (G : Type n)
    [CommGroup K] [Group A] [Group R] [CommGroup B] [Group Y] [Group S] [Group X] [Group G]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace R] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup Y] [IsTopologicalGroup X]
    [T2Space A] [T2Space R] [T2Space B] [T2Space Y] [T2Space S] [T2Space X]
    [CompactSpace K] [CompactSpace B] [LocallyCompactSpace A]
    (D : GroupExtension K A R) (T : GroupExtension B Y S) (E : GroupExtension B X G)
    (_ : D.inl.range ≤ Subgroup.center A) (_ : T.inl.range ≤ Subgroup.center Y)
    (_ : E.inl.range ≤ Subgroup.center X) (_ : TopologicalGroup.IsSES D.inl D.rightHom)
    (_ : TopologicalGroup.IsSES T.inl T.rightHom) (_ : TopologicalGroup.IsSES E.inl E.rightHom)
    (p : K →ₜ* B) (q : R →* S) (_ : IsOpenQuotientMap q) (d : S →* G)
    (a : A →ₜ* Y) (b : A →ₜ* X),
    Over D T p.toMonoidHom q a.toMonoidHom → Over D E p.toMonoidHom (d.comp q) b.toMonoidHom →
    AgreeOverKernel D T E q a.toMonoidHom b.toMonoidHom →
    ∃! g : Y →ₜ* X, CartesianCover E T d g.toMonoidHom ∧ ∀ x, g (a x) = b x

/-- Push a lift out on both sides along any continuous map of compact kernels. -/
def PushLiftAt : Prop :=
  ∀ (B : Type r) (Y : Type s) (S : Type t) (X : Type m) (G : Type n) (C : Type l)
    [CommGroup B] [Group Y] [Group S] [Group X] [Group G] [CommGroup C]
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace G] [TopologicalSpace C]
    [IsTopologicalGroup Y] [IsTopologicalGroup X] [IsTopologicalGroup C]
    [T2Space Y] [T2Space S] [T2Space X] [T2Space C] [CompactSpace B] [CompactSpace C]
    [LocallyCompactSpace Y] [LocallyCompactSpace X]
    (T : GroupExtension B Y S) (E : GroupExtension B X G)
    (ht : T.inl.range ≤ Subgroup.center Y) (he : E.inl.range ≤ Subgroup.center X)
    (_ : TopologicalGroup.IsSES T.inl T.rightHom) (_ : TopologicalGroup.IsSES E.inl E.rightHom)
    (d : S →* G) (g : Y →ₜ* X) (_ : Over T E (MonoidHom.id B) d g.toMonoidHom) (p : B →ₜ* C),
    ∃! f : CentralPushout T ht (kernelToCenter p) →ₜ* CentralPushout E he (kernelToCenter p),
      CartesianCover (changeKernel E he p) (changeKernel T ht p) d f.toMonoidHom ∧
      ∀ y, f (changeKernelMap T ht p y) = changeKernelMap E he p (g y)

/-- Descent in Construction 2.7.1 and the induced maps of Remark 2.7.2. -/
def TorusDescentStatement : Prop :=
  TorusDescentAt.{u,v,w,r,s,t,m,n} ∧ PushLiftAt.{r,s,t,m,n,l}

end Langlands.Endoscopy.Cover
