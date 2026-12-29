import Langlands.Ngo.Hitchin.MarkedTameSheets

/-! # The field of a branch tests the regular locus -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open MarkedModification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {H : CommGroupScheme X.left} {D : Support (X := X) H} {v : D.bad} (d : D.Disc v)
  {F : Type u} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]

local notation "O" => PowerSeries k
local notation "K₀" => LaurentSeries k
local notation "A₀" => CommAlgCat.of (CommRingCat.of k) k

/-- The prescribed Laurent map to the overlap induces the structural map of the
    branch field to the disc. -/
theorem field_to_disc (f : Over.mk (Spec.algebraMap O F ≫ d.p) ⟶ d.overlap)
    (hf : f.left = Spec.algebraMap K₀ F) :
    f ≫ d.toDisc = Over.homMk (Spec.algebraMap O F) rfl := by
  have hm : PowerSeries.map (algebraMap k k) = RingHom.id O := by ext z n; rfl
  have hb : (puncturedSpec A₀).hom = Spec.algebraMap O K₀ := by
    change Spec.map (CommRingCat.ofHom
      ((algebraMap O K₀).comp (PowerSeries.map (algebraMap k k)))) = _
    rw [hm, RingHom.comp_id]
  ext1
  change f.left ≫ (puncturedSpec A₀).hom = Spec.algebraMap O F
  rw [hf, hb, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext x
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq O K₀ F).symm x

/-- The branch field maps into every nonempty open of the curve. -/
theorem range_field [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (V : X.left.Opens) (hv₀ : (V : Set X.left).Nonempty) :
    Set.range (Spec.algebraMap O F ≫ d.p) ⊆ (V : Set X.left) := by
  rintro _ ⟨x, rfl⟩
  have hgen (z : Spec (.of O)) : Spec.algebraMap O F x ⤳ z := by
    have hi : Function.Injective (algebraMap O F) := by
      rw [IsScalarTower.algebraMap_eq O K₀ F]
      exact (algebraMap K₀ F).injective.comp (IsFractionRing.injective O K₀)
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change Ideal.comap (algebraMap O F) x.asIdeal ≤ z.asIdeal
    rw [Ideal.eq_bot_of_prime x.asIdeal, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  let a : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let q := (family X a).hom
  have : IsIso q := inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  have hv : ((q ⁻¹ᵁ V) : Set (family X a).left).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hv₀
    obtain ⟨y, hy⟩ := q.surjective x₀
    exact ⟨y, show q y ∈ (V : Set X.left) by rwa [hy]⟩
  have hσ : Spec.map (CommRingCat.ofHom (RingHom.id k)) ≫ 𝟙 (Spec (.of k)) = a.hom := by
    rw [Category.comp_id, CommRingCat.ofHom_id, Spec.map_id]
    rfl
  have hd := d.d.extend_preimage_ne_bot (RingHom.id k) hσ (q ⁻¹ᵁ V) hv
  have e : d.d.extend (RingHom.id k) hσ ≫ q = d.p := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    have hm : PowerSeries.map (RingHom.id k) = RingHom.id O := by ext z n; rfl
    rw [pullback.lift_snd, hm, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  by_contra hn
  apply hd
  apply eq_bot_iff.mpr
  intro z hz
  change (d.d.extend (RingHom.id k) hσ ≫ q) z ∈ (V : Set X.left) at hz
  rw [e] at hz
  exact (hn (((hgen z).map d.p.continuous).mem_open V.isOpen hz)).elim

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
