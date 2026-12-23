import Langlands.Endoscopy.Rigid.Global.AdelicLocalization
import Langlands.Endoscopy.Rigid.Global.LocalFactorSet

/-! # The adelic class of a family of local extensions

Pass from the local extensions themselves to the adelic class of
Kaletha, *Global rigid inner forms*, §3.5 and to the localizing maps of §3.6.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois AdelicShapiro

universe u

/-- One local rigid extension for every place of the number field. -/
abbrev LocalExtensions (F : Type u) [Field F] [NumberField F] :=
  ∀ v : Place F, UExtension (Completion v) (AlgebraicClosure (Completion v))

namespace LocalExtensions

variable {F : Type u} [Field F] [NumberField F] (W : LocalExtensions F)
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (S : Tower F)

/-- A family of local cocycles obtained by choosing normalized sections. -/
def representatives : Cocycles F := fun v =>
  ⟨(LocalSection.ofExtension (W v)).factorSet, (LocalSection.ofExtension (W v)).continuous_factorSet⟩

theorem represents (v : Place F) : Represents (representatives W) v (W v) :=
  let s := LocalSection.ofExtension (W v)
  ⟨s.s, s.continuous, s.proj, s.incl_factorSet⟩

/-- Product of the localized Shapiro classes, in the adelic complex. -/
def adelic : AdelicComplex.H2 ι S := adelicClass ι (representatives W) S

/-- Every normalized family of factor sets of these extensions gives the same class. -/
theorem adelic_eq (c : Cocycles F) (hc : ∀ v, Represents c v (W v)) :
    adelic W ι S = adelicClass ι c S := by
  choose s hs hproj hfac using hc
  have h1 (v : Place F) : s v 1 = 1 := by
    have h := hfac v 1 1
    rw [(c v).val.normalized, map_one, one_mul, mul_inv_cancel_right] at h
    exact h.symm
  let b (v : Place F) : LocalSection (W v) := ⟨s v, hs v, hproj v, h1 v⟩
  let a (v : Place F) := LocalSection.ofExtension (W v)
  refine adelicClass_congr (representatives W) (fun v => (a v).change (b v))
    (fun v => (a v).continuous_change (b v)) ι S c ?_
  intro v σ τ
  have h : (c v).val (σ, τ) = (b v).factorSet (σ, τ) :=
    (W v).injective_incl ((hfac v σ τ).trans ((b v).incl_factorSet σ τ).symm)
  rw [h]
  exact (a v).change_spec (b v) σ τ

/-- The adelic class is unchanged under isomorphisms of local extensions. -/
theorem adelic_congr (W' : LocalExtensions F)
    (h : ∀ v, ∃ e : (W v).carrier ≃* (W' v).carrier, Continuous e ∧
      (∀ x, e ((W v).incl x) = (W' v).incl x) ∧ ∀ w, (W' v).proj (e w) = (W v).proj w) :
    adelic W ι S = adelic W' ι S := by
  symm
  apply adelic_eq W' ι S (representatives W)
  intro v
  obtain ⟨e, he, hei, hep⟩ := h v
  obtain ⟨s, hs, hproj, hfac⟩ := represents W v
  refine ⟨e ∘ s, he.comp hs, fun σ => (hep _).trans (hproj σ), fun σ τ => ?_⟩
  rw [← hei, hfac, map_mul, map_mul, map_inv]
  rfl

variable {ι S} {E : PExtension ι} {ξ : BandH2 ι}

/-- The localizing map attached to the adelic comparison, without a
specified section at any place. -/
def localizingMap (h : ξ.adelicImage S = adelic W ι S) (hE : E.Represents ξ) (v : Place F) :
    LocalizingMap v E (W v) :=
  AdelicShapiro.localizingMap (representatives W) v h hE (represents W v)

end LocalExtensions

end Langlands.Endoscopy.Rigid.Global
