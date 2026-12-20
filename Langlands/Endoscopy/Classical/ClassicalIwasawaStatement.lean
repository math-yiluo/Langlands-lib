import Langlands.Endoscopy.Classical.SplitBCOpenCellStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellStatement
import Langlands.Representation.Whittaker.BruhatHeredityProof

/-! # Compact models for the p-adic classical Jacquet cells

The geometric conditions on a single subgroup used for flat sections, open-cell
comparison and Whittaker heredity. The remaining conditions for continuation
and heredity are separate inputs.
-/

namespace Langlands.Endoscopy

universe u v

namespace GenericIntertwining.JacquetCell

/-- A compact open subgroup giving the Iwasawa decomposition for `D` and
containing the given long representative. -/
structure CompactModel {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {U : Subgroup G} (C : JacquetCell U) (D : Parabolic G) (K : Subgroup G) : Prop where
  compact : IsCompact (K : Set G)
  isOpen : IsOpen (K : Set G)
  long_mem : C.long ∈ K
  iwasawa : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val

namespace CompactModel

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {U : Subgroup G} {C : JacquetCell U} {D : Parabolic G} {K : Subgroup G}

/-- The compact set and covering identity in `Whittaker.BruhatHeredityStatement`. -/
theorem compactCover (h : C.CompactModel D K) :
    ∃ B : Set G, IsCompact B ∧ ∀ x : G, ∃ p : D.P, ∃ y ∈ B, (p : G) * y = x := by
  refine ⟨K, h.compact, fun x => ?_⟩
  obtain ⟨p, k, e⟩ := h.iwasawa x
  exact ⟨p, k.val, k.property, e.symm⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Assemble a continuation with the geometric fields furnished by `h`. -/
theorem continues (h : C.CompactModel D K) (χ : U →* ℂˣ)
    (π : ℂ → Representation ℂ D.M V) (ω : Module.Dual ℂ V)
    (Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))) (S A : Set ℂ)
    (hl : ∀ f₀ : D.sections (π 0), ∃ f : ∀ z, D.sections (π z), Flat D K π f ∧ f 0 = f₀)
    (hz : 0 ∈ S) (hc : IsPreconnected S) (ho : IsOpen S)
    (hr : A ⊆ S) (ha : IsOpen A) (hn : A.Nonempty)
    (hi : ∀ z ∈ A, ∀ f : D.sections (π z), C.HasIntegral χ D (π z) ω f ((Ω z).val f))
    (han : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
      AnalyticOnNhd ℂ (fun z => (Ω z).val (f z)) S) :
    C.Continues χ D K π ω Ω S A :=
  ⟨h.compact, h.isOpen, h.iwasawa, hl, hz, hc, ho, hr, ha, hn, hi, han⟩

/-- Apply Whittaker heredity to the normalized induction of `D`, using the
compact cover obtained from `h`. -/
theorem heredity [T2Space G] (h : C.CompactModel D K) (χ : U →* ℂˣ)
    (Uₘ : Subgroup D.M) (χₘ : Uₘ →* ℂˣ) (π : Representation ℂ D.M V)
    (hp : IsClosed (D.P : Set G)) (hu : IsClosed (U : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U) (hk : IsOpen (χ.ker : Set U))
    (hg : Whittaker.HeredityGeometry D.P U D.split.projection D.half χ Uₘ χₘ)
    (hs : IsSmooth (π.comp D.split.projection)) :
    Nonempty (Whittaker.functionals Uₘ χₘ π ≃ₗ[ℂ] Whittaker.functionals U χ (D.ind π)) :=
  Whittaker.bruhatHeredity D.P U D.split.projection D.half χ Uₘ χₘ π hp hu h.compactCover
    hl hk hg hs

end CompactModel
end GenericIntertwining.JacquetCell

open scoped Langlands.PadicField.CanonicalLocalField

namespace SplitBC
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

/-- For both split families the scaled lattice used for the long representative
also gives the Iwasawa decomposition for every standard flag. -/
def IwasawaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n),
    (jacquetCell (b := b) F c).CompactModel (standardParabolic F c) (integralModel F b n)

end SplitBC

namespace EvenOrthogonal.MatrixModel
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

/-- In the split case use the given wing if present and either splitting
otherwise. The parabolic and Jacquet cell themselves always use `s`. -/
def SplitIwasawaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (r : {r : F.Carrier // r ^ 2 = d.val}) (s : StandardFlag m d),
    (jacquetCell F s).CompactModel (standardParabolic F s)
      (integralModel F (⟨s.cuts, some (s.wing.getD r)⟩ : StandardFlag m d))

/-- For an anisotropic binary plane allow a compact adapted to the plane,
retaining the original long representative. -/
def NonsplitIwasawaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    (∀ r : F.Carrier, r ^ 2 ≠ d.val) → ∀ s : StandardFlag m d,
      ∃ K : Subgroup (points m d), (jacquetCell F s).CompactModel (standardParabolic F s) K

/-- The two discriminant cases give a compact model for each standard flag. -/
theorem exists_compactModel (hs : SplitIwasawaStatement.{u}) (hn : NonsplitIwasawaStatement.{u})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d) :
    ∃ K : Subgroup (points m d), (jacquetCell F s).CompactModel (standardParabolic F s) K := by
  by_cases h : ∃ r : F.Carrier, r ^ 2 = d.val
  · obtain ⟨r, hr⟩ := h
    exact ⟨_, hs F m d ⟨r, hr⟩ s⟩
  · exact hn F m d (fun r hr => h ⟨r, hr⟩) s

end EvenOrthogonal.MatrixModel
end Langlands.Endoscopy
