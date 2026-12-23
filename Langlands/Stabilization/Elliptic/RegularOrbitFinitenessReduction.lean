import Langlands.Stabilization.Elliptic.RegularAdelicOrbitClosed
import Langlands.Stabilization.Elliptic.StrongClassCompactFiniteness
import Langlands.Stabilization.Elliptic.AdelicClassCompactFiniteness
import Langlands.Stabilization.Elliptic.LocallyFromAdelicLocus
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Langlands.Global.AdelicGroupPolish

/-! # Reduction of the regular elliptic orbit statement to four inputs -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme Global TraceFormula BaseChange MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}

namespace InnerIdentification

/-- Membership in the geometric adelic class gives conjugacy at every place. -/
theorem locallyFrom_of_mem_adelicLocus (e : InnerIdentification J G) (z : StrongClass F J)
    (x : AdelicGroupPoints F G) (hx : x ∈ adelicLocus F G (e.image z)) : e.LocallyFrom z x := by
  intro v K _ _ _ j i
  have h : IsConj
      (Lie.affineMap G (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F) x)
      (Lie.affineMap G
        (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F)
        (e.point z)) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp hx
  let φ : GeometricAdeles F →ₐ[F] K :=
    Algebra.TensorProduct.lift (j.comp (adeleProjection F v)) i (fun _ _ => Commute.all _ _)
  have h2 := (Lie.affineMap G φ).map_isConj h
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp] at h2
  have hl : φ.comp (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F) =
      j.comp (adeleProjection F v) :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hr : φ.comp
      (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F) = i :=
    Algebra.TensorProduct.lift_comp_includeRight _ _ (fun _ _ => Commute.all _ _)
  rw [hl, hr] at h2
  exact h2

end InnerIdentification

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The conjugacy class of `y` is the ordinary orbit used by the descended orbital map. -/
theorem range_twistedConj_id {H : Type*} [Group H] (y : H) :
    Set.range (fun g : H => twistedConj (MonoidHom.id H) g y) = {x : H | IsConj y x} := by
  ext x
  simp only [Set.mem_range, isConj_iff, twistedConj, MonoidHom.id_apply]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, by rw [inv_inv]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c⁻¹, by rw [inv_inv]⟩

/-- The four inputs give the regular elliptic orbit statement. -/
theorem regularOrbitFiniteness_of_inputs
    (hclosed : RegularAdelicOrbitClosedStatement)
    (hstable : StrongClassCompactFinitenessStatement)
    (hadelic : AdelicClassCompactFinitenessStatement)
    (hlocal : LocallyFromAdelicLocusStatement) :
    RegularOrbitFinitenessStatement := by
  intro F _ _ J G _ _ e hJ hG
  have hemb : ∀ (z : StrongClass F J) (y : adelicLocus F G (e.image z)),
      Topology.IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) y.val id) := by
    intro z y
    apply isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id _)
      (by rw [MonoidHom.coe_id]; exact continuous_id)
    rw [range_twistedConj_id]
    exact hclosed e hJ hG z y.val y.property
  refine ⟨fun z x => ⟨e.locallyFrom_of_mem_adelicLocus z x, hlocal e hJ hG z x⟩,
    fun C hC => ⟨?_, fun z y => (hemb z y).isCompact_preimage hC⟩, ?_⟩
  · refine ((hstable e hJ hG C hC).sigma (fun z _ => hadelic e hJ hG z C hC)).subset ?_
    rintro ⟨z, a⟩ ⟨x, hxC, hxa⟩
    refine ⟨⟨x, hxC, ?_⟩, ⟨x, hxC, hxa⟩⟩
    change fromAdeles F G (ConjClasses.mk x) = fromClosure F G (e.image z)
    rw [hxa]
    exact a.property
  · intro z dg _ m f hf hfc y
    have := m.rightInvariant y
    have : (m.quotient y).Regular := (m.compatible y).regular
    have heq : twistedOrbitFunction (MonoidHom.id _) y.val f =
        f ∘ twistedOrbitFunction (MonoidHom.id _) y.val id := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [heq]
    exact (hf.comp (hemb z y).continuous).integrable_of_hasCompactSupport
      (hfc.comp_isClosedEmbedding (hemb z y))

end Langlands.Stabilization.Elliptic
