import Langlands.Endoscopy.Weighted.DiagramFrameGenerators

/-! # Equivariant maps of the reference tori from the pinned frames -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal AbsoluteTorus
open scoped Classical MatrixGroups
set_option maxHeartbeats 2000000

variable {I X Y I' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum I X Y} {Q' : RootDatum I' X' Y'}
  {Γ : Type} {A B A' B' : Type*} [Group Γ] [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  {Z : TorusComplex Γ A B} {Z' : TorusComplex Γ A' B'}

namespace AbsoluteTorus.Cover
variable {R : Type} [CommGroup R] {U : AbsoluteTorus Q Z R} (q : U.Cover)

/-- The projection for a single presentation commutes with the reference action. -/
def Equivariant : Prop := ∀ γ u, q.π (Z.act₀ γ u) = Z.act₁ γ (q.π u)

theorem equivariant_of_simple (b : Q.flip.Base) (h : ∀ γ (i : b.support) t,
    q.π (Z.act₀ γ (U.coroot i.val t)) = Z.act₁ γ (q.π (U.coroot i.val t))) : q.Equivariant := by
  intro γ u
  exact q.simple_ext_hom b (f := q.π.comp (Z.act₀ γ).toMonoidHom)
    (g := (Z.act₁ γ).toMonoidHom.comp q.π) (h γ) u

end AbsoluteTorus.Cover

namespace WordFrame
variable {K : Type} [Field K]
variable {x : (Γ → A) × B} {x' : (Γ → A') × B'}
  (P : WordFrame Z x) (P' : WordFrame Z' x')
  {U : AbsoluteTorus Q Z Kˣ} {V : AbsoluteTorus Q' Z' Kˣ}
  (l : LatticeMap Q Q') (b : Q.flip.Base) (q : U.Cover) (q' : V.Cover)

/-- A comparison on rank one generators between two presentations with
equivariant projections. -/
structure BasedMap extends P.PinnedMap P' l b q q' where
  source_equivariant : q.Equivariant
  target_equivariant : q'.Equivariant

namespace BasedMap
variable {P P' l b q q'} (T : P.BasedMap P' l b q q') (d : U.Weights b)
include T

theorem simplyConnected_action (γ : Γ) (u : A) :
    l.simplyConnected V d (Z.act₀ γ u) = Z'.act₀ γ (l.simplyConnected V d u) := by
  apply P'.inj
  rw [← T.torus,P.action,P'.action,← T.torus,map_mul,map_mul,map_inv,T.outer.word,T.equiv]

variable [Fintype I] [IsAlgClosed K]

include d in
theorem adjoint_action (γ : Γ) (v : B) :
    l.adjoint U V (Z.act₁ γ v) = Z'.act₁ γ (l.adjoint U V v) := by
  obtain ⟨u,rfl⟩ := q.surjective_units b v
  rw [← T.source_equivariant,l.projection q q' d,l.projection q q' d,
    T.simplyConnected_action,T.target_equivariant]

theorem differential (u : A) : l.adjoint U V (Z.d u) = Z'.d (l.simplyConnected V d u) := by
  apply P'.ad_inj
  rw [← T.ambient d,P.diff,P'.diff,← T.torus,map_mul,map_inv,T.twist,T.proj]

variable (hr : ∀ u, Z'.regular u)

/-- Make the map of complexes without specifying permutations of absolute roots. -/
def map : Z.Map Z' where
  f₀ := l.simplyConnected V d
  f₁ := l.adjoint U V
  eq₀ := T.simplyConnected_action d
  eq₁ := T.adjoint_action d
  comm := T.differential d
  regular _ _ := hr _

def transport : P.Transport P' (T.map d hr) where
  shift := T.shift
  φ := T.φ
  ψ := T.ψ
  equiv := T.equiv
  proj := T.proj
  twist := T.twist
  torus := T.torus d
  ambient := T.ambient d
  first := T.outer.word
  second := T.inner.word
  conjugator := T.conjugator
  origin := T.origin
end BasedMap
end WordFrame
end Langlands.Endoscopy.Weighted.WeylCup
