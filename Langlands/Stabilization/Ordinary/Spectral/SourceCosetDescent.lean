import Langlands.Stabilization.Ordinary.Spectral.SourceCosetPacket
import Langlands.Stabilization.Ordinary.Spectral.SupportCoordinates
import Langlands.Stabilization.Ordinary.Spectral.MultiplierTransport

/-! # Discrete descent from identities on averaged double cosets -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] sourceSupportedGroup
open CentralTranslation
universe w u z r l

namespace SourceFactor

variable (L : SourceFactor.{r,l})

/-- An index for the double coset generators of the local Hecke corners. -/
structure Coset where
  K : OpenSubgroup (rationalPoints L.X.G)
  compact : IsCompact (K : Set (rationalPoints L.X.G))
  point : rationalPoints L.X.G

variable (dz : Measure L.C.Z) [dz.IsHaarMeasure]

def generator (x : L.Coset) : L.C.compactTests :=
  normalizedSourceAverage L.C dz (sourceCoset L.X x.K x.compact x.point)

theorem generator_ext {D : Type*} [AddCommGroup D] [Module ℂ D]
    {U V : L.C.compactTests →ₗ[ℂ] D} (h : ∀ x, U (L.generator dz x) = V (L.generator dz x)) : U = V := by
  have he : U.comp (normalizedSourceAverage L.C dz) = V.comp (normalizedSourceAverage L.C dz) :=
    sourceCoset_ext L.X fun K hK g => h ⟨K, hK, g⟩
  ext1 f
  have hf := DFunLike.congr_fun he (sourceRepresentativeTest L.C L.hα f)
  simpa only [LinearMap.comp_apply, normalizedSourceAverage_representative] using hf

end SourceFactor

namespace DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {K : Type} [Field K] [NumberField K] {Idx : Type u} {A : Diagram.{w,u} K Idx}
  (P : Parameters.{w,u,z} A) {i : Idx} (L : SourceFactor.{r,l}) (k : L.Idx)
  (dz : Measure L.C.Z) [dz.IsHaarMeasure]

/-- Character expansions and compatibility of lifts need only be tested
on the averaged double cosets. The family here is independent of lower
slice vanishing. -/
structure CosetDescent (ν : P.Ω i)
    (Good : ∀ j, (P.Ω j → P.Ω i) → ℝ → (L.C.compactTests →ₗ[ℂ] (A.site j).Test) → Prop) : Prop where
  profiles : ∀ j q s g, Good j q s g → ∀ d, ((A.site j).data.component d).FiniteProfiles s
  packets : ∀ j q s g, Good j q s g → ∃ n, ∀ π : (A.site j).data.Support s,
    label (fun d => q ∘ P.coord j d) π = ν → L.CosetPacket k n
      (((A.site j).supportForm π).comp (g.comp (normalizedSourceAverage L.C dz)))
  places : ∀ j q s g, Good j q s g → A.CommonPlaces j (fun x => g (L.generator dz x))
  lift : ∀ j q s g, Good j q s g → ∀ c, (∃ x, c ∈ A.active j (g (L.generator dz x))) →
    ∃ b : L.C.compactTests →ₗ[ℂ] (A.site (A.next j c)).Test,
      (∀ x, (A.link j c).levels.kernel.mkQ (b (L.generator dz x)) =
        (A.link j c).valid.transferMap (g (L.generator dz x))) ∧
      Good (A.next j c) (q ∘ P.push j c) (s + (A.link j c).shift) b

namespace CosetDescent

variable {P L k dz} {ν : P.Ω i} {t : ℝ}
  {Good : ∀ j, (P.Ω j → P.Ω i) → ℝ → (L.C.compactTests →ₗ[ℂ] (A.site j).Test) → Prop}

private theorem vanishing {j : Idx} (c : ProperClass (A.site j).S)
    {g : L.C.compactTests →ₗ[ℂ] (A.site j).Test}
    (h : ∀ x, (A.link j c).valid.transferMap (g (L.generator dz x)) = 0) :
    ∀ f, (A.link j c).valid.transferMap (g f) = 0 := by
  have he : (A.link j c).valid.transferMap.comp g = 0 := L.generator_ext dz h
  exact fun f => DFunLike.congr_fun he f

/-- Keep only the rank and radius range where the induction hypothesis
supplies the transfer kernel identities. -/
def bounded (Good : ∀ j, (P.Ω j → P.Ω i) → ℝ → (L.C.compactTests →ₗ[ℂ] (A.site j).Test) → Prop)
    (j : Idx) (q : P.Ω j → P.Ω i) (s : ℝ) (a : L.C.compactTests → (A.site j).Test) : Prop :=
  A.rank j ≤ A.rank i ∧ 0 ≤ s ∧ ∃ g, Good j q s g ∧ a = fun x => g x

theorem source (h : P.CosetDescent L k dz ν Good) (hn : P.NullThrough (A.rank i)) :
    P.SourceDescent L.C L.hα (offComponents L.ψ {k}) (L.ψ k) ν (bounded Good) := by
  constructor
  · rintro j q s _ ⟨_, _, g, hg, rfl⟩
    exact h.profiles j q s g hg
  · rintro j q s _ ⟨_, _, g, hg, rfl⟩
    obtain ⟨n, he⟩ := h.packets j q s g hg
    refine ⟨n, fun π hπ => ⟨_, (L.cosetPacket_iff k n _).mp (he π hπ), ?_⟩⟩
    intro f
    change (A.site j).supportForm π (g f) = (A.site j).supportForm π
      (g (normalizedSourceAverage L.C dz (sourceRepresentativeTest L.C L.hα f)))
    rw [normalizedSourceAverage_representative]
  · rintro j q s _ ⟨_, _, g, hg, rfl⟩
    obtain ⟨V, hv, hd, he⟩ := h.places j q s g hg
    exact ⟨V, hv, hd, fun f c hc => vanishing c (fun x => he x c hc) f⟩
  · rintro j q s _ ⟨hj, hs, _⟩
    exact hn j hj s hs q ν
  · rintro j q s _ ⟨hj, hs, g, hg, rfl⟩ c ⟨f, hf⟩
    have ha : ∃ x, c ∈ A.active j (g (L.generator dz x)) := by
      by_contra! h0
      exact (A.mem_active j _ c).mp hf (vanishing c (fun x =>
        not_ne_iff.mp (fun hx => h0 x ((A.mem_active j _ c).mpr hx))) f)
    obtain ⟨b, hb, hb'⟩ := h.lift j q s g hg c ha
    have he : (A.link j c).levels.kernel.mkQ.comp b = (A.link j c).valid.transferMap.comp g :=
      L.generator_ext dz hb
    exact ⟨fun x => b x, DFunLike.congr_fun he, (A.decrease j c).le.trans hj,
      add_nonneg hs (A.link j c).shift.coe_nonneg, b, hb', rfl⟩

theorem factor (h : P.CosetDescent L k dz ν Good) (hn : P.NullThrough (A.rank i))
    (ht : 0 ≤ t) {g : L.C.compactTests →ₗ[ℂ] (A.site i).Test} (hg : Good i id t g)
    {a : L.Test → (A.site i).Test} (ha : ∀ x, a x = g x.val) : P.FactorDescent L k ν t a :=
  fun _ => ⟨bounded Good, fun x => g x, h.source hn, ⟨le_rfl, ht, g, hg, rfl⟩, fun x => ha x.val⟩

end CosetDescent
end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
