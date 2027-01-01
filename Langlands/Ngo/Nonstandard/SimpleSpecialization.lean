import Langlands.Ngo.Nonstandard.SimpleParameters

/-! # Specializing prescribed jets to finite extensions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory TensorProduct Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat DeltaCodimension
attribute [local instance] CameralJetCoordinates.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW
open CategoryTheory.Limits
open Module
open MvPolynomial (aeval)
variable {k L K : Type u} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]

namespace LinearJetFiber
variable (F : LinearJetFiber k)

theorem vector_extend (ι : L →ₐ[k] K) (v : L ⊗[k] F.V) :
    F.vector (TensorProduct.map ι.toLinearMap LinearMap.id v) = sm ι.toRingHom ≫ F.vector v := by
  have hcoord (i : F.σ) : (F.basis.baseChange K).equivFun
      (TensorProduct.map ι.toLinearMap LinearMap.id v) i =
      ι ((F.basis.baseChange L).equivFun v i) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => simp [Basis.equivFun_apply]
    | add _ _ h h' => simp only [map_add, Pi.add_apply, h, h']
  have he : aeval (R := k) ((F.basis.baseChange K).equivFun
      (TensorProduct.map ι.toLinearMap LinearMap.id v)) =
      ι.comp (aeval ((F.basis.baseChange L).equivFun v)) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hcoord]
  rw [vector, he, vector, sm, ← Spec.map_comp]
  rfl

theorem vector_extend_point (ι : L →ₐ[k] K) (v : L ⊗[k] F.V) :
    F.vector (TensorProduct.map ι.toLinearMap LinearMap.id v) (IsLocalRing.closedPoint K) =
      F.vector v (IsLocalRing.closedPoint L) := by
  rw [vector_extend, Scheme.Hom.comp_apply]
  exact congrArg (F.vector v) (Subsingleton.elim _ _)

end LinearJetFiber

variable {X : Over (sp k)} {n N : ℕ}
namespace CameralJetCoordinates
variable {C : Over X.left} (J : CameralJetCoordinates X C n N) (h : Function.Surjective J.ev)
    (w₀ : J.Index → k)

/-- A geometric section in an open on the prescribed fibre forces its
generic point into the same open. -/
theorem generic_of_hasSection {U : (J.ambient h w₀).left.Opens} (hs : J.HasSection h w₀ U) :
    (J.fiber h w₀).generic ∈ U := by
  obtain ⟨v, hv, ho⟩ := hs
  have hspec := (J.fiber h w₀).specializes_vector (J.sections.symm v)
    ((J.prescribed_iff w₀ _).mpr (by rwa [Equiv.apply_symm_apply]))
  exact hspec.mem_open U.isOpen (ho ⟨_, rfl⟩)

end CameralJetCoordinates

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup
variable (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left}
    (J : CameralJetCoordinates X (H.E.twistedBase D) n N)
    (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (e : (schemeYoneda (sp k)).obj (J.ambient h w₀) ≅ base X (H.E.twistedBase D))

/-- The sections over the algebraic closure attached to all embeddings of
this parameter have simple discriminant away from the marked support. -/
def SimpleSections (v : L ⊗[k] J.V) : Prop :=
  ∀ (ι : L →ₐ[k] AlgebraicClosure k) (x : sp (AlgebraicClosure k) ⟶ X.left),
    x ≫ X.hom = Spec.algebraMap k (AlgebraicClosure k) →
    x (IsLocalRing.closedPoint (AlgebraicClosure k)) ∉ J.markedSupport →
    H.SimpleAt (J.sectionOver ι v) x

variable {H J h w₀ e}

omit [Algebra k K] in
theorem simpleAt_of_mem_over [Smooth X.hom] {b : sp K ⟶ (J.ambient h w₀).left}
    (hb : b (IsLocalRing.closedPoint K) ∈ H.simpleParameters J h w₀ e)
    {σ : sp K ⟶ sp k} (hs : b ≫ (J.ambient h w₀).hom = σ)
    (x : sp K ⟶ X.left) (hx : x ≫ X.hom = σ)
    (ha : x (IsLocalRing.closedPoint K) ∉ J.markedSupport) :
    H.SimpleAt (pointSection e b hs) x := by
  subst σ
  exact simpleAt_of_mem hb x hx ha

theorem simpleSections_of_mem [Smooth X.hom] (he : J.Compatible h w₀ e) (v : L ⊗[k] J.V)
    (hb : (J.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∈ H.simpleParameters J h w₀ e) :
    H.SimpleSections J v := by
  intro ι x hx ha
  rw [CameralJetCoordinates.sectionOver, ← he]
  apply simpleAt_of_mem_over _ _ x hx ha
  exact Set.mem_of_eq_of_mem ((J.fiber h w₀).vector_extend_point ι v) hb

/-- Shrink any open meeting the prescribed fibre. On the resulting open,
the specified jets suffice to guarantee the simple zero test on every
geometric specialization of every finite parameter. -/
theorem SimpleGeneric.shrink [Smooth X.hom] [IsProper X.hom]
    (hg : H.SimpleGeneric J h w₀ e) (he : J.Compatible h w₀ e)
    {U : (J.ambient h w₀).left.Opens} (hu : J.HasSection h w₀ U) :
    ∃ O : (J.ambient h w₀).left.Opens, O ≤ U ∧ J.HasSection h w₀ O ∧
      ∀ (L : Type u) [Field L] [Algebra k L] [Finite L] (v : L ⊗[k] J.V),
        (J.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∈ O →
        (∀ ι : L →ₐ[k] AlgebraicClosure k,
          jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ
              (J.sectionOver ι v) = fun j => algebraMap k (AlgebraicClosure k) (w₀ j)) →
        H.SimpleSections J v := by
  obtain ⟨V, hv, good⟩ := hg.open_simple
  refine ⟨U ⊓ V, inf_le_left, J.hasSection_of_generic h w₀ _
    ⟨J.generic_of_hasSection h w₀ hu, J.generic_of_hasSection h w₀ hv⟩, ?_⟩
  intro L _ _ _ v hm hj
  let ι : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hs := (J.fiber h w₀).specializes_vector (TensorProduct.map ι.toLinearMap LinearMap.id v)
    ((J.prescribed_iff w₀ _).mpr (hj ι))
  rw [LinearJetFiber.vector_extend_point] at hs
  exact simpleSections_of_mem he v (good _ hm.2 hs)

/-- The prescribed fibre contains suitable parameters over every sufficiently
large finite extension, inside any open it meets geometrically. -/
theorem SimpleGeneric.sections_large [Finite k] [Smooth X.hom] [IsProper X.hom]
    (hg : H.SimpleGeneric J h w₀ e) (he : J.Compatible h w₀ e)
    {U : (J.ambient h w₀).left.Opens} (hu : J.HasSection h w₀ U) :
    ∃ n₀ : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Finite L], n₀ ≤ finrank k L →
      ∃ v : L ⊗[k] J.V, Set.range ((J.fiber h w₀).vector v).base ⊆ (U : Set (J.ambient h w₀).left) ∧
        (∀ ι : L →ₐ[k] AlgebraicClosure k,
          jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp J.δ J.τ
              (J.sectionOver ι v) = fun j => algebraMap k (AlgebraicClosure k) (w₀ j)) ∧
        H.SimpleSections J v := by
  obtain ⟨O, ho, hs, test⟩ := hg.shrink he hu
  obtain ⟨m, hm⟩ := (J.fiber h w₀).vectors_large O (J.meets h w₀ O hs)
  refine ⟨m, ?_⟩
  intro L _ _ _ hL
  obtain ⟨v, hv, hO⟩ := hm L hL
  have jets := fun ι : L →ₐ[k] AlgebraicClosure k => J.jet_sectionOver w₀ ι v hv
  exact ⟨v, fun _ hx => ho (hO hx), jets, test L v (hO ⟨_, rfl⟩) jets⟩

end CameralChartData
end Langlands.Ngo.Nonstandard
