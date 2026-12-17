import Langlands.GroupScheme.Loop.GeometricCosets
import Langlands.GroupScheme.Loop.FrameTranslationProof
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.AlgebraicGeometry.IndSchemeContinuityProof
import Langlands.AlgebraicGeometry.IndSchemeComponentsProof

/-! # Connected components of geometric loop cosets -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open Langlands.Topology

private theorem singleton_fibers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (y : Y) : IsConnected (e ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := e.surjective y
  have h : e ⁻¹' {e x} = {x} := Set.ext fun _ => e.injective.eq_iff
  rw [h]
  exact isConnected_singleton

theorem geometricCosets : GeometricCosetsStatement.{u} := by
  intro K _ _ G _ _ P
  let A := CommAlgCat.of (CommRingCat.of K) K
  let _ : TopologicalSpace (Grassmannian G A) := P.geometricTopology
  let _ := cosetTopology G P
  let e : Cosets G A ≃ₜ Grassmannian G A :=
    (Equiv.ofBijective _ (fieldCosetComparison G K (Or.inl inferInstance))).toHomeomorphOfIsInducing
      ⟨rfl⟩
  have ht (g : (loop G).obj A) : Continuous (translate g) := by
    let i : A ⟶ A := CommAlgCat.ofHom (Algebra.ofId (CommRingCat.of K) K)
    have hi : i = 𝟙 A := by
      apply CommAlgCat.hom_ext
      exact AlgHom.ext (fun _ => rfl)
    have hc := (IndSchemePresentation.geometricContinuity P).1 P (translateNat g)
    change Continuous (translate ((loop G).map i g)) at hc
    rw [hi, (loop G).map_id] at hc
    exact hc
  refine ⟨e.isHomeomorph, ht, ?_, ?_⟩
  · intro hp x
    rw [← e.isQuotientMap.isCoinducing.preimage_connectedComponent (singleton_fibers e) x]
    exact (IndSchemePresentation.geometricComponents P hp (e x)).1.preimage e.continuous
  · intro comm
    let _ : CommGroup ((loop G).obj A) := loopCommGroup G A
    have hl (x : Cosets G A) : Continuous (x * ·) := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (integral G A) x
      apply e.isInducing.continuous_iff.mpr
      have he : e ∘ (QuotientGroup.mk' (integral G A) g * ·) = translate g ∘ e := by
        funext y
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (integral G A) y
        exact (translate_ofCoset g h).symm
      rw [he]
      exact (ht g).comp e.continuous
    let hs : SeparatelyContinuousMul (Cosets G A) :=
      ⟨fun {x} => hl x, fun {x} => by simpa only [mul_comm x] using hl x⟩
    let f : _root_.ConnectedComponents (Cosets G A) ≃ _root_.ConnectedComponents (Grassmannian G A) :=
      Equiv.ofBijective _ (e.isQuotientMap.isCoinducing.connectedComponentsMap_bijective
        (singleton_fibers e))
    refine ⟨hs, f, fun _ => rfl, ?_⟩
    intro f' hf'
    apply Equiv.ext
    intro c
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe (α := Cosets G A) c
    exact hf' x

end Langlands.GroupScheme.Loop
