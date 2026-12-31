import Langlands.Endoscopy.Global.AuxiliarySectionMap

/-! # Extending maps from the old dual group and a central subgroup -/

noncomputable section

open Topology
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

universe u v w

/-- Two realizations of a pair of commuting subgroups, presented by `X` and `C`,
with the same relations on the intersection. Only the source needs to be generated
by the two images. In the auxiliary setting `X` is the original dual group and
`C` parametrizes the centre of the first auxiliary dual group. -/
structure AuxiliaryCentralMap {Γ : Type u} [Group Γ] (A B : MatrixLGroup Γ)
    (X : Type v) (C : Type w) [Group X] [Group C] where
  old : X →* A.dual
  central : C →* A.dual
  old' : X →* B.dual
  central' : C →* B.dual
  commute : ∀ c x, Commute (central c) (old x)
  commute' : ∀ c x, Commute (central' c) (old' x)
  generate : ∀ a : A.dual, ∃ c x, central c * old x = a
  overlap : ∀ c x, central c = old x ↔ central' c = old' x

namespace AuxiliaryCentralMap

variable {Γ : Type u} [Group Γ] {A B : MatrixLGroup Γ}
  {X : Type v} {C : Type w} [Group X] [Group C] (d : AuxiliaryCentralMap A B X C)

private theorem central_of_eq {H : Type*} [Group H] (f : C →* H) (g : X →* H)
    (comm : ∀ c x, Commute (f c) (g x)) (inj : Function.Injective g)
    {c : C} {x : X} (eq : f c = g x) : x ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply inj
  rw [map_mul, map_mul, ← eq, (comm c y).eq]

/-- For injective realizations it is enough to identify the two copies of
the centre of the old group in the central parameter group. -/
def ofCenters (old : X →* A.dual) (central : C →* A.dual)
    (old' : X →* B.dual) (central' : C →* B.dual)
    (commute : ∀ c x, Commute (central c) (old x))
    (commute' : ∀ c x, Commute (central' c) (old' x))
    (generate : ∀ a : A.dual, ∃ c x, central c * old x = a)
    (ho : Function.Injective old) (hc : Function.Injective central)
    (ho' : Function.Injective old') (hc' : Function.Injective central')
    (agree : ∀ x ∈ Subgroup.center X, ∃ c, central c = old x ∧ central' c = old' x) :
    AuxiliaryCentralMap A B X C where
  old := old
  central := central
  old' := old'
  central' := central'
  commute := commute
  commute' := commute'
  generate := generate
  overlap c x := by
    constructor
    · intro e
      obtain ⟨c', h, h'⟩ := agree x (central_of_eq _ _ commute ho e)
      exact (congrArg central' (hc (e.trans h.symm))).trans h'
    · intro e
      obtain ⟨c', h, h'⟩ := agree x (central_of_eq _ _ commute' ho' e)
      exact (congrArg central (hc' (e.trans h'.symm))).trans h

private def product {H : Type*} [Group H] (f : C →* H) (g : X →* H)
    (h : ∀ c x, Commute (f c) (g x)) : C × X →* H :=
  MonoidHom.mk' (fun a => f a.1 * g a.2) fun a b => by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (f b.1),
      (h _ _).eq, mul_assoc, mul_assoc]

private def src := product d.central d.old d.commute
private def dst := product d.central' d.old' d.commute'

private theorem surj : Function.Surjective d.src := by
  intro a
  obtain ⟨c, x, h⟩ := d.generate a
  exact ⟨(c, x), h⟩

private theorem ker_eq : d.src.ker = d.dst.ker := by
  ext p
  change d.central p.1 * d.old p.2 = 1 ↔ d.central' p.1 * d.old' p.2 = 1
  rw [mul_eq_one_iff_eq_inv, mul_eq_one_iff_eq_inv, ← map_inv, ← map_inv, d.overlap]

/-- The induced map between the matrix dual groups. -/
def hom : A.dual →* B.dual :=
  d.src.liftOfSurjective d.surj ⟨d.dst, d.ker_eq.le⟩

private theorem apply_src (p : C × X) : d.hom (d.src p) = d.dst p :=
  d.src.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv d.surj)
    ⟨d.dst, d.ker_eq.le⟩ p

theorem hom_mul (c : C) (x : X) :
    d.hom (d.central c * d.old x) = d.central' c * d.old' x := d.apply_src (c, x)

@[simp] theorem hom_central (c : C) : d.hom (d.central c) = d.central' c := by
  simpa using d.hom_mul c 1

@[simp] theorem hom_old (x : X) : d.hom (d.old x) = d.old' x := by
  simpa using d.hom_mul 1 x

theorem unique (m : A.dual →* B.dual) (hc : ∀ c, m (d.central c) = d.central' c)
    (hx : ∀ x, m (d.old x) = d.old' x) : m = d.hom := by
  apply MonoidHom.ext
  intro a
  obtain ⟨c, x, rfl⟩ := d.generate a
  rw [d.hom_mul, map_mul, hc, hx]

theorem injective : Function.Injective d.hom := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨p, rfl⟩ := d.surj a
  rw [d.apply_src] at ha
  exact d.ker_eq.ge (show p ∈ d.dst.ker from ha)

section Topology

variable [TopologicalSpace X] [TopologicalSpace C] [IsTopologicalGroup X] [IsTopologicalGroup C]
  [SigmaCompactSpace X] [SigmaCompactSpace C]

/-- The product presentation is a quotient map if the source dual is closed
and both factors are sigma compact. -/
private theorem quotient (ha : IsClosed (A.dual : Set (ComplexGL A.n)))
    (hc : Continuous d.central) (hx : Continuous d.old) : IsQuotientMap d.src := by
  let : LocallyCompactSpace (Matrix (Fin A.n) (Fin A.n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin A.n → Fin A.n → ℂ))
  let : LocallyCompactSpace (ComplexGL A.n) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let : LocallyCompactSpace A.dual := ha.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have h : Continuous d.src := (hc.comp continuous_fst).mul (hx.comp continuous_snd)
  exact (d.src.isOpenMap_of_sigmaCompact d.surj h).isQuotientMap h d.surj

theorem continuous (ha : IsClosed (A.dual : Set (ComplexGL A.n)))
    (hc : Continuous d.central) (hx : Continuous d.old)
    (hc' : Continuous d.central') (hx' : Continuous d.old') : Continuous d.hom := by
  rw [(d.quotient ha hc hx).continuous_iff, show d.hom ∘ d.src = d.dst from funext d.apply_src]
  exact (hc'.comp continuous_fst).mul (hx'.comp continuous_snd)

end Topology

variable {s : Γ →* ComplexGL A.n} {t : Γ →* ComplexGL B.n}

/-- Compatibility with the two conjugations on a set of generators. -/
def Intertwines {Y : Type*} (s : Γ →* ComplexGL A.n) (t : Γ →* ComplexGL B.n)
    (f : Y → A.dual) (g : Y → B.dual) : Prop :=
  ∀ σ y, ∃ y', s σ * (f y).val * (s σ)⁻¹ = (f y').val ∧
    t σ * (g y).val * (t σ)⁻¹ = (g y').val

/-- Conjugation compatibility on the two factors gives a section map, to which
`SectionMap.extend` applies over any Weil projection. -/
def sectionMap (hs : ∀ σ, (s σ, σ) ∈ A.group) (ht : ∀ σ, (t σ, σ) ∈ B.group)
    (hc : Intertwines (A := A) (B := B) s t d.central d.central')
    (hx : Intertwines (A := A) (B := B) s t d.old d.old') : SectionMap A B s t where
  hom := d.hom
  source := hs
  target := ht
  equivariant := by
    intro σ a b hab
    obtain ⟨c, x, rfl⟩ := d.generate a
    obtain ⟨c', he, he'⟩ := hc σ c
    obtain ⟨x', hf, hf'⟩ := hx σ x
    have hb : b = d.central c' * d.old x' := by
      apply Subtype.ext
      rw [← hab, Subgroup.coe_mul, Subgroup.coe_mul, ← he, ← hf]
      group
    rw [hb, d.hom_mul, d.hom_mul, Subgroup.coe_mul, Subgroup.coe_mul, ← he', ← hf']
    group

end AuxiliaryCentralMap
end Langlands.Endoscopy.Global
