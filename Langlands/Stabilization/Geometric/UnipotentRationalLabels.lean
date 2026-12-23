import Langlands.Stabilization.Geometric.UnipotentHeightCorrection
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.Stabilization.Geometric.JordanLocalization
import Langlands.Stabilization.Geometric.UnipotentRawExpansion

/-! # Rational unipotent labels in the elliptic part of the expansion -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}

/-- The full local conjugacy classes of rational unipotents at `V`,
retaining the global component of each rational representative. -/
def GlobalKGroup.rationalUnipotentLabels (G : GlobalKGroup F) (V : Finset (Place F)) :
    Set (Σ i, ConjClasses (G.ComponentPoints V (G.indices V i))) :=
  {a | ∃ (i : G.Index) (x : (G.component i).points), (G.component i).Unipotent x ∧
    a = ⟨i, ConjClasses.mk (G.rationalAt V i x)⟩}

namespace DistributionBasis

variable {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

/-- The unipotent factor of a rational elliptic representative belongs to
its orbital class when that class lies over the identity. -/
theorem exists_rational_unipotent (hJ : JordanLocalizationStatement.{u})
    {c : ζ.OrbitalClass V} (he : GlobalCentralTorus.IsGlobalElliptic G V c.val)
    (hu : D.orbital c ∈ D.Γunip) :
    ∃ (i : G.Index) (x : (G.component i).points), (G.component i).Unipotent x ∧
      (⟨G.indices V i, G.rationalAt V i x⟩ : G.Points V) ∈ c.val := by
  obtain ⟨i, x, s, hx, _, hm, _⟩ := he
  obtain ⟨j, y, hy, hyu⟩ := ((unipotentOrbit D).1 c).mp hu
  have hm' := hm
  rw [← Z.orbit_eq_of_point hy] at hm'
  obtain ⟨z, g, heq⟩ := hm'
  obtain rfl : j = G.indices V i := (congrArg Sigma.fst heq).symm
  have hxy : G.rationalAt V i x = Z.embedAt V (G.indices V i) z * MulAut.conj g.val y.val :=
    eq_of_heq (Sigma.mk.inj heq).2
  have hp : GlobalCentralTorus.JordanPair G (G.indices V i) y.val 1 :=
    fun v => (hyu v).hasSemisimplePart_one
  have hz := hp.translate (Z := Z) z g.val
  rw [← hxy, map_one, mul_one] at hz
  have hs : G.rationalAt V i s = Z.embedAt V (G.indices V i) z :=
    funext fun v => hJ ((G.localization v.val).component i) x s _ hx (hz v)
  refine ⟨i, s⁻¹ * x, ?_, ?_⟩
  · obtain ⟨_, a, ha, _, rfl⟩ := hx
    rwa [inv_mul_cancel_left]
  · rw [← Z.orbit_eq_of_point hm]
    refine ⟨z⁻¹, 1, ?_⟩
    change (⟨G.indices V i, G.rationalAt V i (s⁻¹ * x)⟩ : G.Points V) =
      ⟨_, Z.embedAt V (G.indices V i) z⁻¹ *
        MulAut.conj (1 : G.ComponentPoints V (G.indices V i)) (G.rationalAt V i x)⟩
    rw [map_mul, map_inv, hs, map_inv, map_one]
    rfl

/-- Only the classes meeting the rational unipotent locus are needed to
bound the elliptic unipotent indices. -/
theorem finite_elliptic_unipotent_of_labels (hJ : JordanLocalizationStatement.{u})
    (hf : (G.rationalUnipotentLabels V).Finite) : D.ΓellUnip.Finite := by
  let f := fun a : Σ i, ConjClasses (G.ComponentPoints V (G.indices V i)) =>
    Z.orbit (Z.domain V) (G.indices V a.1) (ConjClasses.exists_rep a.2).choose
  refine (((hf.image f).preimage
    (Subtype.val_injective (p := fun c => ∃ s : ζ.SS V,
      Z.HasSemisimpleClass (Z.domain V) c s.val)).injOn).image D.orbital).subset ?_
  rintro _ ⟨⟨c, hc, rfl⟩, hu⟩
  obtain ⟨i, x, hx, hm⟩ := D.exists_rational_unipotent hJ hc hu
  let a := ConjClasses.mk (G.rationalAt V i x)
  let y := (ConjClasses.exists_rep a).choose
  refine ⟨c, ⟨⟨i, a⟩, ⟨i, x, hx, rfl⟩, ?_⟩, rfl⟩
  have hxy : IsConj (G.rationalAt V i x) y :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.exists_rep a).choose_spec.symm
  obtain ⟨g, hg⟩ := isConj_iff.mp hxy
  obtain ⟨h, hh⟩ := (Z.heightCorrection T.arch).conjugator (G.indices V i)
    (G.rationalAt V i x) y (fun v => isConj_iff.mpr ⟨g v, congrFun hg v⟩)
  have hy : (⟨G.indices V i, y⟩ : G.Points V) ∈ c.val := by
    rw [← Z.orbit_eq_of_point hm]
    refine ⟨1, h, ?_⟩
    change (⟨G.indices V i, y⟩ : G.Points V) =
      ⟨_, Z.embedAt V (G.indices V i) 1 * MulAut.conj h.val (G.rationalAt V i x)⟩
    rw [map_one, one_mul, hh]
  exact Z.orbit_eq_of_point hy

end DistributionBasis

namespace UnipotentRawExpansion

variable {A : CoefficientCase.{u,v,w,r} F} {L : OrbitalLevis A} {W : L.WeylOrders}
    (B : UnipotentRawExpansion W)

/-- Identify the indexing of the raw unipotent sums at the smaller level
with the rational classes of each group, up to full local conjugacy. -/
structure RationalIndexing where
  ambient : B.U B.G ≃ ↥(A.G.rationalUnipotentLabels A.V)
  proper : ∀ i, B.U (B.sub i) ≃ ↥((L.levi i).M.G.rationalUnipotentLabels (L.levi i).M.V)

theorem RationalIndexing.finite (E : B.RationalIndexing) (hJ : JordanLocalizationStatement.{u}) :
    A.D.ΓellUnip.Finite ∧ ∀ i, (L.levi i).M.D.ΓellUnip.Finite := by
  refine ⟨A.D.finite_elliptic_unipotent_of_labels hJ ?_,
    fun i => (L.levi i).M.D.finite_elliptic_unipotent_of_labels hJ ?_⟩
  · exact Set.finite_coe_iff.mp (Finite.of_surjective _ E.ambient.surjective)
  · exact Set.finite_coe_iff.mp (Finite.of_surjective _ (E.proper i).surjective)

end UnipotentRawExpansion

end Langlands.Stabilization.Geometric
