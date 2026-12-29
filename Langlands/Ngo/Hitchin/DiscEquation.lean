import Langlands.Ngo.Hitchin.InducedModification
import Langlands.Ngo.Hitchin.BoundaryDisc
import Langlands.AlgebraicGeometry.Picard.AffineLineBundlePicard
import Langlands.AlgebraicGeometry.CurveFinitePullbackDegree
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Affine

/-! # Equations on finite covers of a formal coordinate disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Scheme.IdealSheafData
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem principal {S : Scheme.{u}} [IsAffine S] [Finite S] {I : S.IdealSheafData}
    (hI : I.IsInvertible) : ∃ t : Γ(S, ⊤), I = .ofIdealTop (Ideal.span {t}) := by
  have : Finite (PrimeSpectrum Γ(S, ⊤)) := Finite.of_surjective S.isoSpec.hom
    S.isoSpec.hom.surjective
  have : Finite (MaximalSpectrum Γ(S, ⊤)) := Finite.of_injective _
    MaximalSpectrum.toPrimeSpectrum_injective
  have : Module.Invertible Γ(S, ⊤) Γ(I.toModules, ⊤) :=
    invertible_sections_of_lineBundle (Multidegree.idealLine hI).of
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_one_iff.mp
    (Subsingleton.elim (CommRing.Pic.mk Γ(S, ⊤) Γ(I.toModules, ⊤)) 1)
  let ι : Γ(I.toModules, ⊤) →ₗ[Γ(S, ⊤)] Γ(S, ⊤) := Scheme.Modules.Hom.appₗ I.toModulesι ⊤
  let t := ι (e.symm 1)
  have he : I.ideal ⟨⊤, isAffineOpen_top S⟩ = Ideal.span {t} := by
    ext x
    change x ∈ (I.ideal ⟨⊤, isAffineOpen_top S⟩ : Set Γ(S, ⊤)) ↔ _
    rw [← I.range_toModulesι_app, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨e y, ?_⟩
      have eq : y = e y • e.symm 1 := by apply e.injective; simp
      change ι y = t * e y
      exact (congrArg ι eq).trans (by rw [map_smul, smul_eq_mul, mul_comm])
    · rintro ⟨z, rfl⟩
      refine ⟨z • e.symm 1, ?_⟩
      change ι (z • e.symm 1) = t * z
      rw [map_smul, smul_eq_mul, mul_comm]
  exact ⟨t, le_antisymm (le_of_isAffine (by rw [ideal_top_ofIdealTop, he]))
    (le_of_isAffine (by rw [ideal_top_ofIdealTop, he]))⟩

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {K : CommGroupScheme X.left} {D : Support (X := X) K} {v : D.bad} (d : D.Disc v)
local notation "O" => PowerSeries k

private theorem finite_disc : Finite (Spec (.of O)) := by
  change Finite (PrimeSpectrum O)
  let a : PrimeSpectrum O := ⟨⊥, inferInstance⟩
  have h : (Set.univ : Set (PrimeSpectrum O)) ⊆ {a, IsLocalRing.closedPoint O} := by
    intro p _
    exact SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed O p
  exact Set.finite_univ_iff.mp ((Set.finite_singleton _ |>.insert a).subset h)

variable [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]

/-- The coordinate disc maps flatly to the original curve. -/
theorem flat_disc [IsIntegral X.left] : Flat d.p := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  apply Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint (k := k)
  refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
  rw [specializes_iff_forall_open]
  intro U hU hu
  let V : X.left.Opens := ⟨U, hU⟩
  let a : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let q := (family X a).hom
  have : IsIso q := inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  have hv : ((q ⁻¹ᵁ V) : Set (family X a).left).Nonempty := by
    obtain ⟨y, hy⟩ := q.surjective (genericPoint X.left)
    exact ⟨y, show q y ∈ U by rwa [hy]⟩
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
  change (d.d.extend (RingHom.id k) hσ ≫ q) z ∈ U at hz
  rw [e] at hz
  exact (hn (((genericPoint_specializes z).map d.p.continuous).mem_open hU hz)).elim

/-- An invertible ideal on a finite cover admits a single equation on the
pullback of the disc. -/
theorem equation [IsIntegral X.left] {Z : Scheme.{u}} (p : Z ⟶ X.left) [IsFinite p]
    {I : Z.IdealSheafData} (hI : I.IsInvertible) :
    let T := (Over.pullback p).obj (Over.mk d.p)
    ∃ t : Γ(T.left, ⊤), I.comap T.hom = .ofIdealTop (Ideal.span {t}) := by
  have := finite_disc (k := k)
  have := d.flat_disc
  have : Finite ↥(pullback d.p p : Scheme) := Set.finite_univ_iff.mp (by
    simpa using (pullback.fst d.p p).finite_preimage Set.finite_univ)
  apply principal (S := pullback d.p p)
  exact hI.comap_of_flat (pullback.snd d.p p)

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
