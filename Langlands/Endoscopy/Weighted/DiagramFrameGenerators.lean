import Langlands.Endoscopy.Weighted.DiagramCartanCover
import Langlands.Endoscopy.Weighted.DiagramReferencePeriods
import Langlands.Endoscopy.Weighted.FoldedComparison
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Transport of reference frames by rank one generators -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal AbsoluteTorus
open scoped Classical MatrixGroups
set_option maxHeartbeats 2000000

variable {I X Y I' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum I X Y} {Q' : RootDatum I' X' Y'}
  {Γ : Type} {A B A' B' : Type*} [Group Γ] [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  {Z : TorusComplex Γ A B} {Z' : TorusComplex Γ A' B'}

/-- Test equality of maps out of the simply connected torus on the simple
coroots, even for noncommutative targets. -/
theorem AbsoluteTorus.Cover.simple_ext_hom {R : Type} [CommGroup R] {U : AbsoluteTorus Q Z R}
    (q : U.Cover) (b : Q.flip.Base) {G : Type*} [Group G] {f g : A →* G}
    (h : ∀ i : b.support, ∀ t, f (U.coroot i.val t) = g (U.coroot i.val t)) (a : A) :
    f a = g a := by
  obtain ⟨t,rfl⟩ := q.simple_surjective b a
  change (∏ i : b.support, U.coroot i.val (t i)) ∈ f.eqLocus g
  exact Subgroup.prod_mem _ fun i _ => h i _

theorem AbsoluteTorus.LatticeMap.projection {R : Type} [CommGroup R]
    {U : AbsoluteTorus Q Z R} {V : AbsoluteTorus Q' Z' R}
    (l : LatticeMap Q Q') (q : U.Cover) (q' : V.Cover) {b : Q.flip.Base}
    (d : U.Weights b) (a : A) :
    l.adjoint U V (q.π a) = q'.π (l.simplyConnected V d a) := by
  change ((l.adjoint U V).comp q.π) a = (q'.π.comp (l.simplyConnected V d)) a
  refine q.simple_ext_hom b (fun i t => ?_) a
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,l.simple]
  apply V.root_ext
  intro j
  obtain ⟨k,rfl⟩ := l.idx.surjective j
  rw [l.adjoint_root,Equiv.symm_apply_apply,q.cartan,q'.cartan,l.pair]

namespace WordFrame
variable {K : Type} [Field K]

/-- Present the pair of normalizer elements at each group element by a
common ordered list of simple representatives. Match the two sets of
rank one maps on upper and lower unipotent subgroups. -/
structure RankOnePair (K I : Type) [Field K] {J J' : Type*} [Group J] [Group J']
    (φ : J →* J') (n : Γ → J) (n' : Γ → J') where
  left : I → SL(2,K) →* J
  right : I → SL(2,K) →* J'
  onRoot : ∀ i (r s : Fin 2) (h : r ≠ s) (u : K),
    φ (left i (Matrix.SpecialLinearGroup.transvection h u)) =
      right i (Matrix.SpecialLinearGroup.transvection h u)
  letters : Γ → List I
  source : ∀ w, n w = ((letters w).map fun i => left i (FoldedLift.reflection K)).prod
  target : ∀ w, n' w = ((letters w).map fun i => right i (FoldedLift.reflection K)).prod

namespace RankOnePair
variable {J J' : Type*} [Group J] [Group J'] {φ : J →* J'} {n : Γ → J} {n' : Γ → J'}
  (P : RankOnePair K I φ n n')

omit [Group Γ] in
theorem image (i : I) (g : SL(2,K)) : φ (P.left i g) = P.right i g := by
  refine Matrix.SL2.transvection_induction (fun x => φ (P.left i x) = P.right i x) (P.onRoot i) ?_ g
  intro x y ex ey
  rw [map_mul,map_mul,map_mul,ex,ey]

omit [Group Γ] in
include P in
theorem word (w : Γ) : φ (n w) = n' w := by
  rw [P.source,P.target,map_list_prod,List.map_map]
  simp only [Function.comp_def,P.image]

end RankOnePair

variable {x : (Γ → A) × B} {x' : (Γ → A') × B'}
  (P : WordFrame Z x) (P' : WordFrame Z' x')
  {U : AbsoluteTorus Q Z Kˣ} {V : AbsoluteTorus Q' Z' Kˣ}
  (l : LatticeMap Q Q') (b : Q.flip.Base) (q : U.Cover) (q' : V.Cover)

/-- Compare the pinnings using maps of the two groups and presentations of
both words. Check the torus embeddings only on the simple diagonal matrices. -/
structure PinnedMap where
  shift : A'
  φ : P.J →* P'.J
  ψ : P.J' →* P'.J'
  equiv : ∀ w g, φ (P.σ w • g) = P'.σ w • φ g
  proj : ∀ g, ψ (P.π g) = P'.π (φ g)
  twist : ∀ g, ψ (P.θ g) = P'.θ (ψ g)
  outer : RankOnePair K b.support φ P.n P'.n
  innerIndex : Type
  inner : RankOnePair K innerIndex φ P.m P'.m
  source : ∀ i t, outer.left i (FoldedLift.diagonal t) = P.j (U.coroot i.val t)
  target : ∀ i t, outer.right i (FoldedLift.diagonal t) = P'.j (V.coroot (l.idx i.val) t)
  left : ∀ i : b.support, ∀ t, P.ad (q.π (U.coroot i.val t)) = P.π (P.j (U.coroot i.val t))
  right : ∀ i : b.support, ∀ t, P'.ad (q'.π (V.coroot (l.idx i.val) t)) =
    P'.π (P'.j (V.coroot (l.idx i.val) t))
  conjugator : P'.g = P'.j shift * φ P.g
  origin : ψ P.s = P'.s

namespace PinnedMap
variable {P P' l b q q'} (T : P.PinnedMap P' l b q q') (d : U.Weights b)

theorem torus (a : A) : T.φ (P.j a) = P'.j (l.simplyConnected V d a) := by
  change (T.φ.comp P.j) a = (P'.j.comp (l.simplyConnected V d)) a
  refine q.simple_ext_hom b (fun i t => ?_) a
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,l.simple,← T.source,T.outer.image,T.target]

include d in
theorem ambient [Fintype I] [IsAlgClosed K] (v : B) :
    T.ψ (P.ad v) = P'.ad (l.adjoint U V v) := by
  obtain ⟨a,rfl⟩ := q.surjective_units b v
  change ((T.ψ.comp P.ad).comp q.π) a = ((P'.ad.comp (l.adjoint U V)).comp q.π) a
  refine q.simple_ext_hom b (fun i t => ?_) a
  simp only [MonoidHom.comp_apply,T.left,T.proj,← T.source,T.outer.image,T.target]
  rw [l.projection q q' d,l.simple,T.right]

/-- Use the maps of complexes obtained from matching reference actions. -/
def transport [Fintype I] [IsAlgClosed K] (a : l.Actions U V) :
    P.Transport P' (a.map d q) where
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

end PinnedMap
end WordFrame
end Langlands.Endoscopy.Weighted.WeylCup
