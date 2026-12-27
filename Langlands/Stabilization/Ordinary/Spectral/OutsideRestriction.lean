import Langlands.Stabilization.Ordinary.Spectral.ConstituentTransfer

/-! Restriction of a proper transpose to ordinary classes and their outside fibres. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4500

open MeasureTheory Set Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure

open LeviInputs.Level
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe v w r
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {N : S.Levi} {Y : Type*} [MeasurableSpace Y] {T : OrbitMeasure.{v} P N Y}
    (C : T.Constituents)

/-- The ordinary classes in an enlarged orbit system, with their entire
induction multisets including the exceptional parameters. -/
structure Extension where
  embed : L.Rep N ↪ Y
  disc : ∀ M : ↥(Iio N), ↥(P.disc M.val) ↪ T.disc M.val
  parts : ∀ (z : Parameter L N) ρ, C.parts z.1.property.le (disc z.1 ρ) z.2 =
    (P.constituents z.1.property.le ρ z.2).map embed

/-- Outside labels for each proper Levi. The ratio may vary with the twist. -/
structure Outside (T : OrbitMeasure.{v} P N Y) where
  Label : ↥(Iio N) → Type r
  disc : ∀ M : ↥(Iio N), T.disc M.val → Label M → ℂ
  ratio : ∀ z : Parameter L N, Label z.1 → ℂ

namespace Outside

variable (Z : T.Outside)

def weight (a : T.Sources) : ℂ := ∑' c, Z.disc a.1.1 a.2 c * Z.ratio a.1 c

end Outside

namespace Extension

variable {C} (E : Extension C) (Z : T.Outside)
    {t : ℝ} {G : GlobalLabels.{w} P t} (D : OutsideData G)

/-- The discrete comparison on each proper Levi and the matching
of the outside ratios on the original spherical labels. -/
structure Agreement where
  label : ∀ (M : ↥(Iio N)) (ρ : P.disc M.val), G.Fibre ρ ↪ Z.Label M
  same : ∀ M ρ σ, Z.disc M (E.disc M ρ) (label M ρ σ) =
    (G.component M.val).data.aDisc σ.val.val.val
  extra : ∀ M ρ c, c ∉ range (label M ρ) → Z.disc M (E.disc M ρ) c = 0
  missing : ∀ M j, j ∉ range (E.disc M) → ∀ c, Z.disc M j c = 0
  ratio : ∀ (z : Parameter L N) ρ σ, Z.ratio z (label z.1 ρ σ) =
    D.ratio z.1.val N σ.val (D.parameter z.1.property.le z.2)

variable [DecidableEq Y]

theorem count (π : L.Rep N) (z : Parameter L N) (ρ : P.disc z.1.val) :
    (C.parts z.1.property.le (E.disc z.1 ρ) z.2).count (E.embed π) =
      (P.constituents z.1.property.le ρ z.2).count π := by
  rw [E.parts, Multiset.count_map_eq_count' _ _ E.embed.injective]

def copies (π : L.Rep N) :
    (ordinaryParts P N).Copies π ↪ C.Copies (E.embed π) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl (Parameter L N)) fun z =>
    Function.Embedding.sigmaMap (E.disc z.1) fun ρ =>
      (finCongr (E.count π z ρ).symm).toEmbedding

theorem in_range (π : L.Rep N) (b : C.Copies (E.embed π))
    (hb : b.2.1 ∈ range (E.disc b.1.1)) : b ∈ range (E.copies π) := by
  rcases b with ⟨z,j,n⟩
  change j ∈ range (E.disc z.1) at hb
  obtain ⟨ρ,rfl⟩ := hb
  let e := finCongr (E.count π z ρ).symm
  refine ⟨⟨z,ρ,e.symm n⟩, ?_⟩
  exact congrArg (fun i => (⟨z,E.disc z.1 ρ,i⟩ : C.Copies (E.embed π))) (e.apply_symm_apply n)

theorem outside {y : Y} (hy : y ∉ range E.embed) (b : C.Copies y) :
    b.2.1 ∉ range (E.disc b.1.1) := by
  rcases b with ⟨z,j,n⟩
  change j ∉ range (E.disc z.1)
  rintro ⟨ρ,rfl⟩
  have hm := Multiset.count_pos.mp (Fin.pos n)
  rw [E.parts] at hm
  obtain ⟨π,_,he⟩ := Multiset.mem_map.mp hm
  exact hy ⟨π,he⟩

namespace Agreement

variable {E Z D} (H : E.Agreement Z D)
include H

omit [DecidableEq Y] in
theorem weight (z : Parameter L N) (ρ : P.disc z.1.val) :
    Z.weight ⟨z,E.disc z.1 ρ⟩ = D.weight z.1.property.le ρ z.2 := by
  unfold Outside.weight OutsideData.weight
  rw [← (H.label z.1 ρ).injective.tsum_eq (f := fun c =>
    Z.disc z.1 (E.disc z.1 ρ) c * Z.ratio z c) (fun {c} hc => by
      by_contra hn
      exact hc (by simp only [H.extra _ _ c hn, zero_mul]))]
  refine tsum_congr fun σ => ?_
  rw [H.same, H.ratio]
  rfl

omit [DecidableEq Y] in
theorem zero (a : T.Sources) (ha : a.2 ∉ range (E.disc a.1.1)) : Z.weight a = 0 := by
  simp [Outside.weight, H.missing _ _ ha]

theorem off {y : Y} (hy : y ∉ range E.embed) : C.proper Z.weight y = 0 := by
  unfold Constituents.proper
  refine (tsum_congr (g := fun _ => (0 : ℂ)) fun b => ?_).trans tsum_zero
  rw [H.zero _ (E.outside hy b), mul_zero]

theorem inside (π : L.Rep N) :
    C.proper Z.weight (E.embed π) = ∑' x, (InducingSum.proper D N π).row x := by
  unfold Constituents.proper
  rw [← (E.copies π).injective.tsum_eq (f := fun b : C.Copies (E.embed π) =>
    S.weight N b.1.1.val * Z.weight ⟨b.1,b.2.1⟩) (fun {b} hb => by
      by_contra hn
      exact hb (by
        simp only [H.zero ⟨b.1,b.2.1⟩ (fun h => hn (E.in_range π b h)), mul_zero]))]
  refine Eq.trans ?_ ((OrdinaryParts.copies P N π).tsum_eq (InducingSum.proper D N π).row)
  refine tsum_congr fun b => ?_
  exact congrArg (S.weight N b.1.1.val * ·) (H.weight b.1 b.2.1)

theorem proper (π : L.Rep N) (hs : Summable (InducingSum.proper D N π).row) :
    C.proper Z.weight (E.embed π) =
      spectralCoefficient D N π - InducingSum.diagonal G N π := by
  rw [H.inside π]
  have he := hs.hasSum
  rw [InducingSum.proper_row] at he
  have ht := (InducingSum.diagonal_hasSum D N π).add_compl he
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht.tsum_eq.symm)

end Agreement
end Extension
end Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure
