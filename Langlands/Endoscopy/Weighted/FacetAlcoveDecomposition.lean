import Langlands.Endoscopy.Weighted.FacetAlcoveBruhat
import Langlands.Endoscopy.Weighted.FacetAlcoveCover
import Langlands.Endoscopy.Weighted.FacetApartmentConjugator
import Langlands.Endoscopy.Weighted.FacetKPApartment
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.Endoscopy.Weighted.FacetSpecial
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof
import Mathlib.GroupTheory.DoubleCoset

/-! # Double cosets for a pair of pointwise alcove fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y r u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ c₁ c₂ : ToralPoint D ℚ} {N : ℕ}

omit [FiniteDimensional ℝ V] in
/-- Two pointwise alcove fixers suffice for the normalizer decomposition.
The translating element chosen by conjugacy of maximal split tori works
simultaneously at all positions of the chart. -/
theorem Inherited.normalizer_cover_of_lattice
    (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hc₁ : t.Regular c₁) (hc₂ : t.Regular c₂)
    (Y : Inherited t S W v₀ e P) (g : rationalPoints Y.C.G) :
    ∃ h : rationalPoints Y.C.G, Y.C.NormalizesSplitTorus h ∧
      ∃ a ∈ Y.C.alcoveFixer t c₁, ∃ b ∈ Y.C.alcoveFixer t c₂, g = a * h * b := by
  obtain ⟨𝔅, hV, hUR⟩ := bruhatTitsCompletionCertificate.{u}
  let Bd := 𝔅.datum F Y.C.G Y.C.redG
  have hP : Bd.base.SatisfiesApartmentAxioms := (hV F Y.C.G Y.C.redG).affineRootSystem.apartmentAxioms
  have hL := kpAdjointCompatible 𝔅 hV hUR F Y.C.G Y.C.redG hP
  have hcommon : Bd.base.toValuationBuildingData.HasCommonApartments :=
    (hV F Y.C.G Y.C.redG).existenceOfBuilding.building.hasCommonApartments _
  obtain ⟨d, hn, hd⟩ := Y.C.exists_apartment_conjugator Bd Y.base.special.maxApartment
  have hlat : Y.C.HasTranslatedKPLattices Bd hP t d := by
    intro v hv
    exact Chart.exists_kpLatticeAt_in_apartment hL hd
      (hA 𝔅 hV hUR hN hD Y.words Y.realizes hv hP)
  exact Chart.normalizer_cover Y.f hN hD Y.words Y.realizes hc₁ hc₂ hcommon hn hlat g

/-- Two-alcove form of the Bruhat decomposition from the comparison of
Lie lattices and the lifting theorem for the Iwahori–Weyl group. -/
theorem Inherited.twoAlcoveBruhat_of_lattice_lift
    (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hB : IwahoriWeylLiftStatement.{i,x,y,r,u,w})
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hc₁ : t.Regular c₁) (hc₂ : t.Regular c₂)
    (Y : Inherited t S W v₀ e P) (g : rationalPoints Y.C.G) :
    ∃! n : t.iwahoriWeyl v₀, ∃ h : rationalPoints Y.C.G, Y.C.Lifts t n h ∧
      ∃ a ∈ Y.C.alcoveFixer t c₁, ∃ b ∈ Y.C.alcoveFixer t c₂, g = a * h * b := by
  exact Chart.bruhat_of_normalizer Y.realizes h₀ hc₁ hc₂ g
    (fun h hh => ((hB hN hD he h₀ Y).2 h hh).exists)
    (Inherited.normalizer_cover_of_lattice hA hN hD hc₁ hc₂ Y g)

namespace Chart

variable {C : Chart R P}

/-- Any lift of the motion represents its cell in the double quotient. -/
theorem Lifts.mk_eq_iff_mem_alcoveCell {n : t.iwahoriWeyl v₀}
    {h : rationalPoints C.G} (hh : C.Lifts t n h) (g : rationalPoints C.G) :
    DoubleCoset.mk (C.alcoveFixer t c₁) (C.alcoveFixer t c₂) h =
      DoubleCoset.mk (C.alcoveFixer t c₁) (C.alcoveFixer t c₂) g ↔
      g ∈ C.alcoveCell t c₁ c₂ n := by
  rw [DoubleCoset.eq]
  refine ⟨fun hmem => ⟨h, hh, hmem⟩, ?_⟩
  rintro ⟨h', hh', a, ha, b, hb, rfl⟩
  have hd : h⁻¹ * h' ∈ C.alcoveFixer t c₂ := by
    apply mem_alcoveFixer_iff.mpr
    intro v hv _
    exact carries_self_iff.mp ((hh' v hv).trans (hh v hv).symm)
  exact ⟨a, ha, _, (C.alcoveFixer t c₂).mul_mem hd hb, by group⟩

/-- The double quotient parametrized by motions via any choice of lifts. -/
def alcoveEquiv (hC : C.Realizes t) (h₀ : t.Position v₀)
    (hc₁ : t.Regular c₁) (hc₂ : t.Regular c₂)
    (hlift : ∀ n : t.iwahoriWeyl v₀, ∃ h : rationalPoints C.G, C.Lifts t n h)
    (hcover : ∀ g : rationalPoints C.G, ∃ n : t.iwahoriWeyl v₀, g ∈ C.alcoveCell t c₁ c₂ n) :
    t.iwahoriWeyl v₀ ≃ DoubleCoset.Quotient
      (C.alcoveFixer t c₁ : Set (rationalPoints C.G)) (C.alcoveFixer t c₂) := by
  refine Equiv.ofBijective
    (fun n => DoubleCoset.mk (C.alcoveFixer t c₁) (C.alcoveFixer t c₂) (hlift n).choose)
    ⟨?_, ?_⟩
  · intro n m he
    obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.eq.mp he
    exact ((hlift n).choose_spec.unique_doubleCoset (hlift m).choose_spec
      hC h₀ hc₁ hc₂ ha hb hab).symm
  · intro q
    obtain ⟨n, hn⟩ := hcover q.out
    exact ⟨n, ((Lifts.mk_eq_iff_mem_alcoveCell (hlift n).choose_spec q.out).mpr hn).trans
      (DoubleCoset.out_eq' q)⟩

theorem alcoveEquiv_apply_eq_iff (hC : C.Realizes t) (h₀ : t.Position v₀)
    (hc₁ : t.Regular c₁) (hc₂ : t.Regular c₂)
    (hlift : ∀ n : t.iwahoriWeyl v₀, ∃ h : rationalPoints C.G, C.Lifts t n h)
    (hcover : ∀ g : rationalPoints C.G, ∃ n : t.iwahoriWeyl v₀, g ∈ C.alcoveCell t c₁ c₂ n)
    (n : t.iwahoriWeyl v₀) (g : rationalPoints C.G) :
    alcoveEquiv hC h₀ hc₁ hc₂ hlift hcover n =
      DoubleCoset.mk (C.alcoveFixer t c₁) (C.alcoveFixer t c₂) g ↔
      g ∈ C.alcoveCell t c₁ c₂ n :=
  Lifts.mk_eq_iff_mem_alcoveCell (hlift n).choose_spec g

end Chart

/-- Specialization to one pointwise alcove fixer. -/
theorem iwahoriBruhat_of_lattice_lift (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hB : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) : IwahoriBruhatStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ c₀ N hN hD he h₀ hc _ Y g
  exact Inherited.twoAlcoveBruhat_of_lattice_lift hA hB hN hD he h₀ hc hc Y g

end Langlands.Endoscopy.Weighted.Facet
