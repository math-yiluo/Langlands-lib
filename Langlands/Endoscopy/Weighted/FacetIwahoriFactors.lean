import Langlands.Endoscopy.Weighted.FacetHeckeMotion
import Langlands.Endoscopy.Weighted.FacetSplitFlat

/-! # Linear and translation factors of the chart normalizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v l : ToralPoint D ℚ} {w : D.X ≃ₗ[ℤ] D.X}

namespace Transport

theorem one_mem_linearWeyl : (1 : D.X ≃ₗ[ℤ] D.X) ∈ t.linearWeyl :=
  ⟨(leviWeyl D R).one_mem, fun _ => Iff.rfl⟩

open private Langlands.Endoscopy.Weighted.Facet.Transport.translations_zero from
  Langlands.Endoscopy.Weighted.FacetHeckeMotion

theorem zero_mem_translations : (0 : ToralPoint D ℚ) ∈ t.translations :=
  Langlands.Endoscopy.Weighted.Facet.Transport.translations_zero

/-- Restrict an invertible motion to positions, extending by the identity. -/
private theorem restrict_permutation (f h : ToralPoint D ℚ → ToralPoint D ℚ)
    (hf : ∀ v, t.Position v → t.Position (f v)) (hh : ∀ v, t.Position v → t.Position (h v))
    (hl : Function.LeftInverse h f) (hr : Function.RightInverse h f) :
    ∃ n : Equiv.Perm (ToralPoint D ℚ), (∀ v, ¬t.Position v → n v = v) ∧
      ∀ v, t.Position v → n v = f v := by
  classical
  let n : Equiv.Perm (ToralPoint D ℚ) :=
    { toFun := fun v => if t.Position v then f v else v
      invFun := fun v => if t.Position v then h v else v
      left_inv := fun v => by
        by_cases hv : t.Position v
        · simp only [ite_eq_left hv, ite_eq_left (hf v hv), hl v]
        · simp only [ite_eq_right hv]
      right_inv := fun v => by
        by_cases hv : t.Position v
        · simp only [ite_eq_left hv, ite_eq_left (hh v hv), hr v]
        · simp only [ite_eq_right hv] }
  exact ⟨n, fun _ hv => ite_eq_right hv, fun _ hv => ite_eq_left hv⟩

theorem exists_iwahoriWeyl_translation (v₀ : ToralPoint D ℚ) (hl : l ∈ t.translations) :
    ∃ n : t.iwahoriWeyl v₀, t.IsTranslation n l := by
  have hi : t.RationalDirection (-l) := by
    intro τ χ
    rw [LinearMap.neg_apply, hl.1 τ χ, LinearMap.neg_apply]
  obtain ⟨n, hn, he⟩ := restrict_permutation (t := t) (· + l) (· + -l)
    (fun _ hv => SubsystemMotion.position_add hv hl.1)
    (fun _ hv => SubsystemMotion.position_add hv hi)
    (by intro v; simp [add_assoc]) (by intro v; simp [add_assoc])
  refine ⟨⟨n, Subgroup.subset_closure ⟨hn, 1, one_mem_linearWeyl, l, hl, ?_⟩⟩, he⟩
  intro v hv
  rw [he v hv, weylMotion_apply]
  change v + l = v₀ + (v - v₀) + l
  abel

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {g h : rationalPoints C.G}

namespace Chart

open Langlands.GroupScheme GeometricLie

theorem Realizes.exists_iwahoriWeyl_linear (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hw : w ∈ t.linearWeyl) :
    ∃ n : t.iwahoriWeyl v₀, ∀ v, t.Position v → n.val v = weylMotion v₀ w v := by
  have hi (a : D.X ≃ₗ[ℤ] D.X) (v : ToralPoint D ℚ) :
      weylMotion v₀ a.symm (weylMotion v₀ a v) = v := by
    simp only [weylMotion_apply, add_sub_cancel_left]
    have hx : toralMotion a.symm (toralMotion a (v - v₀)) = v - v₀ := by
      ext χ
      simp [toralMotion_apply]
    rw [hx]
    abel
  obtain ⟨n, hn, he⟩ := Transport.restrict_permutation (t := t) (weylMotion v₀ w)
    (weylMotion v₀ w.symm) (fun _ => ht.position_weylMotion h₀ hw)
    (fun _ => ht.position_weylMotion h₀ (Transport.symm_mem_linearWeyl hw)) (hi w) (hi w.symm)
  refine ⟨⟨n, Subgroup.subset_closure ⟨hn, w, hw, 0, Transport.zero_mem_translations, ?_⟩⟩, he⟩
  intro v hv
  rw [he v hv, add_zero]

theorem Lifts.mul {n m : t.iwahoriWeyl v₀} (hg : C.Lifts t n g) (hh : C.Lifts t m h) :
    C.Lifts t (n * m : t.iwahoriWeyl v₀) (g * h) :=
  fun v hv => (hh v hv).trans (hg _ (Transport.position_iwahoriWeyl m hv))

theorem Lifts.inv {n : t.iwahoriWeyl v₀} (hg : C.Lifts t n g) :
    C.Lifts t (n⁻¹ : t.iwahoriWeyl v₀) g⁻¹ := by
  intro v hv
  have hp : t.Position (n.val.symm v) := Transport.position_iwahoriWeyl n⁻¹ hv
  have h := (hg _ hp).symm
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- Lifting the affine generators into a fixed subgroup suffices for lifting their closure. -/
theorem lifts_of_generators (N : Subgroup (rationalPoints C.G))
    (hlin : ∀ w ∈ t.linearWeyl, ∃ g ∈ N, ∀ v, t.Position v → C.Carries v (weylMotion v₀ w v) g)
    (htr : ∀ l ∈ t.translations, ∃ g ∈ N, ∀ v, t.Position v → C.Carries v (v + l) g)
    (ht : C.Realizes t) (h₀ : t.Position v₀) {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : n ∈ t.iwahoriWeyl v₀) : ∃ g ∈ N, C.Lifts t n g := by
  induction hn using Subgroup.closure_induction with
  | mem n hn =>
    obtain ⟨-, w, hw, l, hl, he⟩ := hn
    obtain ⟨g, hg, hg'⟩ := hlin w hw
    obtain ⟨h, hh, hh'⟩ := htr l hl
    refine ⟨h * g, N.mul_mem hh hg, fun v hv => ?_⟩
    rw [he v hv]
    exact (hg' v hv).trans (hh' _ (ht.position_weylMotion h₀ hw hv))
  | one =>
    exact ⟨1, N.one_mem, fun v _ => carries_self_iff.mpr (C.fixer v).one_mem⟩
  | mul a b ha hb ha' hb' =>
    obtain ⟨g, hg, hg'⟩ := ha'
    obtain ⟨h, hh, hh'⟩ := hb'
    exact ⟨g * h, N.mul_mem hg hh, Lifts.mul (n := ⟨a, ha⟩) (m := ⟨b, hb⟩) hg' hh'⟩
  | inv a ha ha' =>
    obtain ⟨g, hg, hg'⟩ := ha'
    exact ⟨g⁻¹, N.inv_mem hg, Lifts.inv (n := ⟨a, ha⟩) hg'⟩

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

variable {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] [IsAffineHom T'.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} {b : T'.toGrp ⟶ C.G}

/-- Maximal split subtori of the same geometric chart torus have the same rational points. -/
theorem split_range_le (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ x, s ≫ a.hom.hom = C.point x)
    (hb : IsMaximalSplitTorus b)
    (hs' : ∀ s : GeometricLie.Points K T'.toGrp, ∃ x, s ≫ b.hom.hom = C.point x) :
    (rationalPoints.map b).range ≤ (rationalPoints.map a).range := by
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  have hcomm (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T'.toGrp.X) (y : U ⟶ T.toGrp.X) :
      Commute (x ≫ b.hom.hom) (y ≫ a.hom.hom) := by
    have e1 : (Over.pullback (algebraBaseMap F K)).map (x ≫ b.hom.hom) =
        ((Over.pullback (algebraBaseMap F K)).map x ≫ (C.torusFactorHom hb hs').hom.hom) ≫
          C.torusIncl.hom.hom := by
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (fun q => (Over.pullback (algebraBaseMap F K)).map x ≫ q.hom.hom)
        (C.torusFactorHom_comp hb hs').symm
    have e2 : (Over.pullback (algebraBaseMap F K)).map (y ≫ a.hom.hom) =
        ((Over.pullback (algebraBaseMap F K)).map y ≫ (C.torusFactorHom ha hs).hom.hom) ≫
          C.torusIncl.hom.hom := by
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (fun q => (Over.pullback (algebraBaseMap F K)).map y ≫ q.hom.hom)
        (C.torusFactorHom_comp ha hs).symm
    apply (Over.pullback (algebraBaseMap F K)).map_injective
    rw [Functor.map_mul, Functor.map_mul, e1, e2]
    exact (commute_comp_hom C.torusIncl _ _).eq
  obtain ⟨f, hf⟩ := ha.exists_factor_of_commute hb.1.1 b hcomm
  rintro _ ⟨x, rfl⟩
  refine ⟨rationalPoints.map f x, ?_⟩
  rw [← hf]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem normalizesSplitTorus_iff (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ x, s ≫ a.hom.hom = C.point x) :
    C.NormalizesSplitTorus g ↔ g ∈ Subgroup.normalizer
      ((rationalPoints.map a).range : Set (rationalPoints C.G)) := by
  constructor
  · rintro ⟨T', _, b, hb, hs', hg⟩
    rw [le_antisymm (split_range_le ha hs hb hs') (split_range_le hb hs' ha hs)] at hg
    exact hg
  · exact fun hg => ⟨T, inferInstance, a, ha, hs, hg⟩

local notation "Nₐ" => Subgroup.normalizer (MonoidHom.range (rationalPoints.map a) : Set (rationalPoints (Chart.G C)))
local notation "Zₐ" => Subgroup.centralizer (MonoidHom.range (rationalPoints.map a) : Set (rationalPoints (Chart.G C)))

variable (hnorm : ∀ n : rationalPoints C.G,
    n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G)) →
    ∃ f ∈ C.reflectionGroup v₀, C.Fixes v₀ f ∧ ∀ s : rationalPoints T.toGrp,
      n * rationalPoints.map a s * n⁻¹ = f * rationalPoints.map a s * f⁻¹)

omit [IsAffineHom T.X.hom] in
include hnorm in
/-- Each normalizer coset modulo the centralizer contains a fixer of the special point. -/
theorem exists_fixing_factor {g : rationalPoints C.G} (hg : g ∈ Nₐ) :
    ∃ f ∈ Nₐ, C.Fixes v₀ f ∧ f⁻¹ * g ∈ Zₐ := by
  obtain ⟨f, -, hf, hc⟩ := hnorm g hg
  have hz : f⁻¹ * g ∈ Zₐ := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨s, rfl⟩
    calc
      _ = f⁻¹ * (f * rationalPoints.map a s * f⁻¹) * g := by group
      _ = f⁻¹ * (g * rationalPoints.map a s * g⁻¹) * g := by rw [hc]
      _ = _ := by group
  refine ⟨f, ?_, hf, hz⟩
  have he := (Nₐ).mul_mem hg ((Nₐ).inv_mem (Subgroup.centralizer_le_normalizer _ hz))
  simpa using he

include hnorm in
/-- Recover the two lift assertions from the action of the special fixer and centralizer. -/
theorem lifts_of_factors (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ x, s ≫ a.hom.hom = C.point x)
    (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hlin : ∀ w ∈ t.linearWeyl, ∃ f ∈ Nₐ, ∀ v, t.Position v → C.Carries v (weylMotion v₀ w v) f)
    (hfix : ∀ f ∈ Nₐ, C.Fixes v₀ f → ∃ w ∈ t.linearWeyl, ∀ v, t.Position v →
      C.Carries v (weylMotion v₀ w v) f)
    (htr : ∀ l ∈ t.translations, ∃ z ∈ Zₐ, ∀ v, t.Position v → C.Carries v (v + l) z)
    (hcent : ∀ z ∈ Zₐ, ∃ l ∈ t.translations, ∀ v, t.Position v → C.Carries v (v + l) z) :
    (∀ n : t.iwahoriWeyl v₀, ∃ g, C.NormalizesSplitTorus g ∧ C.Lifts t n g) ∧
    (∀ g, C.NormalizesSplitTorus g → ∃! n : t.iwahoriWeyl v₀, C.Lifts t n g) := by
  constructor
  · intro n
    obtain ⟨g, hg, hg'⟩ := lifts_of_generators Nₐ hlin (by
      intro l hl
      obtain ⟨z, hz, hz'⟩ := htr l hl
      exact ⟨z, Subgroup.centralizer_le_normalizer _ hz, hz'⟩) ht h₀ n.property
    exact ⟨g, (normalizesSplitTorus_iff ha hs).mpr hg, hg'⟩
  · intro g hg
    obtain ⟨f, hf, hf₀, hz⟩ := exists_fixing_factor hnorm ((normalizesSplitTorus_iff ha hs).mp hg)
    obtain ⟨w, hw, hw'⟩ := hfix f hf hf₀
    obtain ⟨l, hl, hl'⟩ := hcent _ hz
    obtain ⟨n, hn⟩ := ht.exists_iwahoriWeyl_linear h₀ hw
    obtain ⟨m, hm⟩ := Transport.exists_iwahoriWeyl_translation v₀ hl
    have hnf : C.Lifts t n f := by
      intro v hv
      rw [hn v hv]
      exact hw' v hv
    have hmz : C.Lifts t m (f⁻¹ * g) := by
      intro v hv
      rw [hm v hv]
      exact hl' v hv
    have hnm : C.Lifts t (n * m : t.iwahoriWeyl v₀) g := by
      simpa only [mul_inv_cancel_left] using Lifts.mul (n := n) (m := m) hnf hmz
    exact ⟨n * m, hnm, fun p hp => Lifts.unique (n := p) (m := n * m) hp hnm ht h₀⟩

end Chart
end Langlands.Endoscopy.Weighted.Facet
