import Langlands.Endoscopy.Archimedean.SpectralRows
import Langlands.Endoscopy.Archimedean.CompactInterpolation

/-! # Spectral projection and simultaneous transfer for a finite union of components -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open PW.Levi PW.Levi.Characters
open scoped Classical

universe u v p q g h x y l i b c z w a e r

/-- Ordinary spectral data for one component. The image is described by Weyl
invariants and interpolation is needed only on single discrete inducing blocks. -/
structure TraceModel (A : Tests.{u,v}) (X : Type x) where
  Levi : Type l
  [finite : Finite Levi]
  C : Levi → Characters.{x,i,b,c,z} X
  W : Type w
  [group : Group W]
  action : W →* (Families (data C) ≃L[ℂ] Families (data C))
  transport : ∀ σ y, (fun f => values (data C) (action σ f) y) ∈
    eigenSpan C LinearMap.id (label (data C) (types C) y)
  Φ : A.test →ₗ[ℂ] Families (data C)
  image : LinearMap.range Φ = fixed (data C) action
  inducing : Spectrum.{a,e} A.test
  [order : PartialOrder inducing.Label]
  interpolate : Interpolation A inducing
  link : SupportLink inducing (spectrum (data C) (types C) Φ)

attribute [instance] TraceModel.finite TraceModel.group TraceModel.order

namespace TraceModel

variable {A : Tests.{u,v}} {X : Type x} (M : TraceModel A X)

abbrev coords := spectrum (data M.C) (types M.C) M.Φ

/-- The family obtained by retaining precisely the indicated spectral types. -/
def cut (s : Set X) (f : A.test) := project (data M.C) (types M.C) s (M.Φ f)

end TraceModel

section Components

variable {I : Type p} {A : I → Tests.{u,v}} {X : Type x}
  (M : ∀ k, TraceModel (A k) X)

/-- Tagging the Levi index by the component keeps the elliptic bases separate. -/
def combinedCharacters (a : Σ k, (M k).Levi) := (M a.1).C a.2

def combinedTransform : Source A →ₗ[ℂ] Families (data (combinedCharacters M)) where
  toFun f a := (M a.1).Φ (f a.1) a.2
  map_add' f g := by funext a; simp only [Pi.add_apply, map_add]; rfl
  map_smul' t f := by funext a; simp only [RingHom.id_apply, Pi.smul_apply, map_smul]; rfl

abbrev combinedSpectrum :=
  spectrum (data (combinedCharacters M)) (types (combinedCharacters M)) (combinedTransform M)

end Components

/-- The ordinary and stable transforms for one auxiliary group. The stable
coordinates are read from the corresponding ordinary spectral types. -/
structure StableModel (B : Target.{u,v}) (H : Type h) (V : Type y) [Group H] [MulAction H V] where
  ordinary : TraceModel.{u,v,y,l,i,b,c,z,w,a,e} B.toTests (Orbits H V)
  Point : Type r
  ν : Point → Orbits H V
  Ψ : B.Stable →ₗ[ℂ] (Point → ℂ)
  injective : Function.Injective Ψ
  projection : ∀ f y, (∀ x, ordinary.coords.label x = ν y → ordinary.coords.transform f x = 0) →
    Ψ (B.ker.mkQ f) y = 0

/-- Given the ordinary trace models and character identities, one common
spectral projection realizes the corresponding cuts of all the transfers.
In particular all three compact type conclusions hold. -/
def FiniteTypeTransferStatement : Prop :=
  ∀ {I : Type p} {D : Type q} [Finite I] [Finite D]
    (A : I → Tests.{u,v}) (B : D → Target.{u,v})
    (T : ∀ d, Source A →ₗ[ℂ] (B d).Stable)
    {G : Type g} {U : Type x} [Group G] [MulAction G U] [Finite G]
    {H : D → Type h} {V : D → Type y} [∀ d, Group (H d)] [∀ d, MulAction (H d) (V d)]
    (j : ∀ d, ParameterMap (H d) G (V d) U)
    (M : ∀ k, TraceModel.{u,v,x,l,i,b,c,z,w,a,e} (A k) (Orbits G U))
    (N : ∀ d, StableModel.{u,v,h,y,l,i,b,c,z,w,a,e,r} (B d) (H d) (V d)),
    (∀ d y, (fun f => (N d).Ψ (T d f) y) ∈
      eigenSpan (combinedCharacters M) (combinedTransform M) ((j d).orbit ((N d).ν y))) →
    (∀ (s : Finset (Orbits G U)) (f : Source A), ∃ g : Source A,
      (∀ k, (M k).Φ (g k) = (M k).cut ↑s (f k)) ∧
      ∀ d y, (N d).Ψ (T d g) y =
        if (j d).orbit ((N d).ν y) ∈ s then (N d).Ψ (T d f) y else 0) ∧
    Control A B T

end Langlands.Endoscopy.Archimedean.CompactTransfer
