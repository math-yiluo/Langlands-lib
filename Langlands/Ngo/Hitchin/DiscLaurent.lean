import Langlands.Ngo.Hitchin.DiscDominance
import Mathlib.RingTheory.LaurentSeries

/-! # The Laurent point of a formal disc on a geometric curve -/

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin.FormalDisc

variable {k K : Type u} [Field k] [Field K]
  {X : Over (Spec (.of k))} {t : Spec (.of K) ⟶ Spec (.of k)}
  (δ : FormalDisc X t)

/-- Extending a disc along the identity of its field gives the disc itself. -/
theorem extend_id : δ.extend (RingHom.id K) spec_id_comp = δ.map := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans δ.over.symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    rw [show PowerSeries.map (RingHom.id K) = RingHom.id _ from RingHom.ext fun f => congrFun PowerSeries.map_id f,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    rfl

/-- The generic point of the disc, as a morphism from the spectrum of the field
of Laurent series. -/
abbrev laurent : Spec (.of (LaurentSeries K)) ⟶ Spec (.of (PowerSeries K)) :=
  Spec.map (ofHom (algebraMap (PowerSeries K) (LaurentSeries K)))

variable [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]

/-- On the geometric curve of a smooth geometrically connected curve, the Laurent
point of every formal disc lies in every nonempty open. -/
theorem laurent_mem (V : (family X (Over.mk t)).left.Opens)
    (hV : (V : Set (family X (Over.mk t)).left).Nonempty) (x : Spec (.of (LaurentSeries K))) :
    (laurent ≫ δ.map) x ∈ V := by
  have hne := δ.extend_preimage_ne_bot (RingHom.id K) spec_id_comp V hV
  rw [extend_id] at hne
  have hO : (δ.map ⁻¹ᵁ V : Set (Spec (.of (PowerSeries K)))).Nonempty := by
    by_contra h
    exact hne (TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp h))
  have dense : DenseRange (laurent (K := K)) := by
    change DenseRange (PrimeSpectrum.comap (algebraMap (PowerSeries K) (LaurentSeries K)))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp
        (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))]
    exact bot_le
  obtain ⟨y, hy⟩ := dense.exists_mem_open (δ.map ⁻¹ᵁ V).isOpen hO
  rw [Subsingleton.elim x y]
  exact hy

/-- The Laurent point of a formal disc, as a point of a nonempty open of the
geometric curve. -/
def laurentLift (V : (family X (Over.mk t)).left.Opens)
    (hV : (V : Set (family X (Over.mk t)).left).Nonempty) :
    Spec (.of (LaurentSeries K)) ⟶ V :=
  IsOpenImmersion.lift V.ι (laurent ≫ δ.map) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact δ.laurent_mem V hV x)

@[reassoc (attr := simp)]
theorem laurentLift_ι (V : (family X (Over.mk t)).left.Opens)
    (hV : (V : Set (family X (Over.mk t)).left).Nonempty) :
    δ.laurentLift V hV ≫ V.ι = laurent ≫ δ.map :=
  IsOpenImmersion.lift_fac _ _ _

end Langlands.Ngo.Hitchin.FormalDisc
