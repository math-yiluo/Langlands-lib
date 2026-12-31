import Langlands.Endoscopy.Weighted.FacetAlcoveGeneric
import Langlands.Endoscopy.Weighted.FacetAlcoveDecomposition
import Langlands.Endoscopy.Weighted.FacetSplitAlignment
import Langlands.Endoscopy.Weighted.FacetIwahoriLiftProof

/-! # Bruhat decomposition for the full pointwise fixers of chart alcoves -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F]

section Alignment

variable {G T : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : T ⟶ G} {j : S.toGrp ⟶ G} {d₁ d₂ : rationalPoints G}

/-- With both apartments aligned to the same torus the two translating
points can differ. The normalizer transports from one to the other. -/
private theorem aligned_conj_mem (b₁ b₂ : T ≅ S.toGrp)
    (h₁ : b₁.hom ≫ j ≫ (G.innerIso d₁).hom = a)
    (h₂ : b₂.hom ≫ j ≫ (G.innerIso d₂).hom = a)
    (n : normalizerPoints j) (z : rationalPoints G) (hz : z ∈ (rationalPoints.map a).range) :
    d₁ * n.val * d₂⁻¹ * z * (d₁ * n.val * d₂⁻¹)⁻¹ ∈ (rationalPoints.map a).range := by
  obtain ⟨t, rfl⟩ := hz
  have e₂ := congrArg (fun f => rationalPoints.map f t) h₂
  have he : j ≫ (G.innerIso d₁).hom = b₁.inv ≫ a := by rw [← h₁, Iso.inv_hom_id_assoc]
  have e₁ (s : rationalPoints S.toGrp) := congrArg (fun f => rationalPoints.map f s) he
  simp only [rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e₁ e₂
  rw [← e₂, show d₁ * n.val * d₂⁻¹ *
      (d₂ * rationalPoints.map j (rationalPoints.map b₂.hom t) * d₂⁻¹) * (d₁ * n.val * d₂⁻¹)⁻¹ =
      d₁ * (n.val * rationalPoints.map j (rationalPoints.map b₂.hom t) * n.val⁻¹) * d₁⁻¹ by group,
    normalizerPoints_conj_map j n, e₁]
  exact ⟨_, rfl⟩

private theorem aligned_normalizes (b₁ b₂ : T ≅ S.toGrp)
    (h₁ : b₁.hom ≫ j ≫ (G.innerIso d₁).hom = a)
    (h₂ : b₂.hom ≫ j ≫ (G.innerIso d₂).hom = a) (n : normalizerPoints j) :
    d₁ * n.val * d₂⁻¹ ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints G)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  refine ⟨aligned_conj_mem b₁ b₂ h₁ h₂ n z, fun hz => ?_⟩
  have h := aligned_conj_mem b₂ b₁ h₂ h₁ n⁻¹ _ hz
  rw [Subgroup.coe_inv, show d₂ * n.val⁻¹ * d₁⁻¹ *
      (d₁ * n.val * d₂⁻¹ * z * (d₁ * n.val * d₂⁻¹)⁻¹) * (d₂ * n.val⁻¹ * d₁⁻¹)⁻¹ = z by group] at h
  exact h

end Alignment

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ c₁ c₂ : ToralPoint D ℚ} {N : ℕ}

theorem Chart.KPFixerAt.conj_mem_fixer {C : Chart R P} {Bd : KPBuildingDatum C.G}
    {x : Bd.base.Apartment} {d p : rationalPoints C.G} {v : ToralPoint D ℚ}
    (hv : C.KPFixerAt Bd v x d) (hP : Bd.base.SatisfiesApartmentAxioms)
    (hp : p ∈ Bd.base.sharpFixer {x}) : d * p * d⁻¹ ∈ C.fixer v := by
  apply (hv _).mpr
  apply Bd.base.toValuationBuildingData.conj_mem_compactStabilizer
  exact Bd.base.toValuationBuildingData.sharpFixer_le_compactStabilizer hP.topologyCompatible
    (Set.mem_singleton x) hp

/-- Normalizer covering for the full fixers of two arbitrary chart positions
in a normalized chart with a maximal split torus in its apartment. -/
theorem Chart.Realizes.normalizer_cover_fixer {C : Chart R P} (ht : C.Realizes t)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (hA : C.MaxApartment) (hc₁ : t.Position c₁) (hc₂ : t.Position c₂)
    (g : rationalPoints C.G) :
    ∃ h : rationalPoints C.G, C.NormalizesSplitTorus h ∧
      ∃ a ∈ C.fixer c₁, ∃ b ∈ C.fixer c₂, g = a * h * b := by
  obtain ⟨𝔅, hV, hU⟩ := bruhatTitsCompletionCertificate.{u}
  let Bd := 𝔅.datum F C.G C.redG
  have hP : Bd.base.SatisfiesApartmentAxioms := (hV F C.G C.redG).affineRootSystem.apartmentAxioms
  have hcommon : Bd.base.toValuationBuildingData.HasCommonApartments :=
    (hV F C.G C.redG).existenceOfBuilding.building.hasCommonApartments _
  obtain ⟨T, hT, a, ha, hs⟩ := hA
  have hS : FacetTameSplitFullLatticeStatement.{i,x,y,r,u} :=
    facetTameSplitFullLattice_of_chevalley facetChevalleyDescent kpSplitChevalleyLattices
  obtain ⟨d₁, x₁, b₁, h₁, hf₁⟩ := exists_aligned_fixer_of_splitLattices
    kpLieGaloisTransport hS 𝔅 hV hU hN hD hw ht hc₁ ha hs
  obtain ⟨d₂, x₂, b₂, h₂, hf₂⟩ := exists_aligned_fixer_of_splitLattices
    kpLieGaloisTransport hS 𝔅 hV hU hN hD hw ht hc₂ ha hs
  obtain ⟨p, hp, n, q, hq, heq⟩ :=
    (ApartmentQuotient.hasCommonTranslatedApartment_iff_factorization
      Bd.base.apartment.sharpFixerFamily).mp hcommon x₁ x₂ (d₁⁻¹ * g * d₂)
  refine ⟨_, ⟨T, hT, a, ha, hs, aligned_normalizes (CommGroupScheme.groupIso b₁)
    (CommGroupScheme.groupIso b₂) h₁ h₂ n⟩, _, hf₁.conj_mem_fixer hP hp,
    _, hf₂.conj_mem_fixer hP hq, ?_⟩
  calc
    g = d₁ * (d₁⁻¹ * g * d₂) * d₂⁻¹ := by group
    _ = _ := by rw [heq]; group

/-- The two-alcove decomposition uses generic representatives of the two
alcoves and uniqueness of the lifted motion on each double coset. -/
theorem Inherited.twoAlcoveBruhat
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hc₁ : t.Regular c₁) (hc₂ : t.Regular c₂)
    (Y : Inherited t S W v₀ e P) (g : rationalPoints Y.C.G) :
    ∃! n : t.iwahoriWeyl v₀, ∃ h : rationalPoints Y.C.G, Y.C.Lifts t n h ∧
      ∃ a ∈ Y.C.alcoveFixer t c₁, ∃ b ∈ Y.C.alcoveFixer t c₂, g = a * h * b := by
  apply Chart.bruhat_of_normalizer Y.realizes h₀ hc₁ hc₂ g
    (fun h hh => ((iwahoriWeylLift hN hD he h₀ Y).2 h hh).exists)
  obtain ⟨v, hv, -, hv'⟩ := Y.realizes.exists_fixer_eq_alcoveFixer hN hD Y.words hc₁
  obtain ⟨z, hz, -, hz'⟩ := Y.realizes.exists_fixer_eq_alcoveFixer hN hD Y.words hc₂
  rw [← hv', ← hz']
  exact Y.realizes.normalizer_cover_fixer hN hD Y.words Y.base.special.maxApartment hv hz g

/-- Each rational point belongs to the double coset of a lift of a unique
Iwahori–Weyl element for the pointwise alcove fixer. -/
theorem iwahoriBruhat : IwahoriBruhatStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ c₀ N hN hD he h₀ hc _ Y g
  exact Inherited.twoAlcoveBruhat hN hD he h₀ hc hc Y g

end Langlands.Endoscopy.Weighted.Facet
