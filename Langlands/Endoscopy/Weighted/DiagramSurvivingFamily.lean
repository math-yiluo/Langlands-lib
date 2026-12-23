import Langlands.Endoscopy.Weighted.DiagramMatchingClasses

/-! # A single Lie index set for the surviving twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open scoped GeometricLie

universe a b d e v

namespace Unramified.SurvivingClasses

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {r : P.L.rows.regular} {h : ℕ} {ι κ : Fin h → Type}
  (A : SurvivingClasses P r ι) (f : ∀ i, κ i ≃ ι i)

/-- Change the Lie indices independently over each numbered twist. -/
def reindex : SurvivingClasses P r κ where
  pos := A.pos
  I := A.I
  N := A.N
  ϕ := A.ϕ ∘ Equiv.sigmaCongrRight f
  family := by
    let g := Equiv.sigmaCongrRight f
    refine ⟨A.family.le, A.family.le_levi, A.family.normal,
      fun p q => A.family.conj (g p) (g q), ?_, ?_, fun p => A.family.centralizer_le (g p)⟩
    · exact fun p q he hc => g.injective (A.family.separates (g p) (g q) he hc)
    · intro p x hx
      obtain ⟨q, hq, hc⟩ := A.family.covers (g p) x hx
      obtain ⟨q, rfl⟩ := g.surjective q
      exact ⟨q, hq, hc⟩
  size := A.size
  label := A.label ∘ Equiv.sigmaCongrRight f
  g := A.g ∘ Equiv.sigmaCongrRight f
  mem q := A.mem _
  move q := A.move _
  connected q := A.connected _
  locus q := A.locus _
  misses k hk := A.misses k fun q => by
    obtain ⟨p, rfl⟩ := (Equiv.sigmaCongrRight f).surjective q
    exact hk p

theorem card_reindex (k : P.Rep r) :
    Nat.card {q // (A.reindex f).label q = k} = Nat.card {q // A.label q = k} :=
  Nat.card_congr ((Equiv.sigmaCongrRight f).subtypeEquiv fun _ => Iff.rfl)

end Unramified.SurvivingClasses

section Replace

variable {G : Type} [Group G] {𝔤 : Type} [MulAction G 𝔤]
  {Γ : Type} [Group Γ] [MulAction Γ 𝔤] {R : Type} [Group R]
  {j : R →* G} {N : Subgroup G} {Z₀ : 𝔤} {Y J : Type} {t : Y → G}

/-- Replace the representatives over a prescribed subset of twists,
leaving the other, possibly empty, sets of representatives unchanged. -/
theorem Unramified.RepresentsTwistedLieClasses.replace {S : Y → Set 𝔤}
    (hS : RepresentsTwistedLieClasses Γ j N Z₀ t S)
    {p : Y → Prop} (Z : Subtype p → J → 𝔤)
    (hZ : ∀ i,
      let C := transportedClass Γ (lieOrbit N Z₀) (t i.val)
      let H := rationalConjugate j N (t i.val)
      Set.range (Z i) ⊆ C ∧ (∀ v ∈ C, ∃ k, ∃ a ∈ H, a • Z i k = v) ∧
        (∀ k k', ∀ a ∈ H, a • Z i k = Z i k' → k = k')) :
    ∃ S', RepresentsTwistedLieClasses Γ j N Z₀ t S' ∧
      ∀ i, S' i.val = Set.range (Z i) := by
  classical
  let S' (i : Y) := if hi : p i then Set.range (Z ⟨i, hi⟩) else S i
  refine ⟨S', ⟨?_, ?_, ?_⟩, fun i => dite_eq_left i.property⟩
  · intro i
    unfold S'
    split
    · exact (hZ _).1
    · exact hS.1 i
  · intro i v hv
    unfold S'
    split
    · next hi =>
        obtain ⟨k, a, ha, he⟩ := (hZ ⟨i, hi⟩).2.1 v hv
        exact ⟨_, ⟨k, rfl⟩, a, ha, he⟩
    · exact hS.2.1 i v hv
  · intro i
    unfold S'
    split
    · next hi =>
        rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ a ha he
        exact congrArg (Z ⟨i, hi⟩) ((hZ ⟨i, hi⟩).2.2 k k' a ha he)
    · exact hS.2.2 i

/-- The fibre of the set of pairs over `i`, enumerated by an injective family. -/
def diagramFibreEquiv (S : Y → Set 𝔤) (i : Y) (Z : J → 𝔤)
    (h : S i = Set.range Z) (hi : Function.Injective Z) :
    J ≃ {q : {q : Y × 𝔤 // q.2 ∈ S q.1} // q.val.1 = i} :=
  Equiv.ofBijective (fun k => ⟨⟨(i, Z k), h.symm ▸ Set.mem_range_self k⟩, rfl⟩) (by
    constructor
    · intro k l he
      exact hi (congrArg (fun q => q.val.val.2) he)
    · rintro ⟨⟨⟨i', v⟩, hv⟩, he⟩
      change i' = i at he
      subst i'
      have hm : v ∈ Set.range Z := h ▸ (show v ∈ S i from hv)
      obtain ⟨k, rfl⟩ := hm
      exact ⟨k, rfl⟩)

end Replace

section Common

open scoped CategoryTheory.MonObj
attribute [local instance] DiagramUnramifiedCharts.affineGroup

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {X : Type v} {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {r : P.L.rows.regular}
  {T : HyperspecialTwistData D.M B} {L : RationalLevi P T} {E : DiagramExponential D.G}
  {Z₀ : Additive (lieKernel D.G (SeparableClosure F))} {Y J : Type}

local notation "Ω" => SeparableClosure F
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Surviving indices before numbering. -/
abbrev DiagramSurvivors (T : HyperspecialTwistData D.M B) (t : Y → D.G.affinePoints 𝔸) :=
  {i // twistSurvives Γ B ⊤ T.base T.unit (t i)}

/-- The groups, points and label multiplicities after using the same
Lie indices at every integral twist. -/
structure DiagramSurvivingFamily (r : P.L.rows.regular) (L : RationalLevi P T)
    (E : DiagramExponential D.G) (t : Y → D.G.affinePoints 𝔸)
    {h : ℕ} (z : Fin h ≃ DiagramSurvivors T t)
    (Z : DiagramSurvivors T t → J → Additive (lieKernel D.G Ω)) where
  classes : SurvivingClasses P r (fun _ : Fin h => J)
  finite : Finite J
  groups : ∀ i,
    classes.I i = (rationalTwistSubgroup (twistRationalMap F D.G) T.I (t (z i).val)).map L.f ∧
    classes.N i = (rationalTwistSubgroup (twistRationalMap F D.G) T.N (t (z i).val)).map L.f
  point : ∀ q, classes.ϕ q = L.point (descentPoint B E.exp T.base (t (z q.1).val) (Z (z q.1) q.2))
  count : ∀ k, k ∈ Set.range classes.label →
    let m := ((P.sums r).connected k).relIndex (P.R.space.centralizer ((P.sums r).δ k))
    Nat.card {q // classes.label q = k} * m = h ∧ Nat.card {q // classes.label q = k} = h / m

/-- Use the common representatives only over the surviving twists. -/
def DiagramClassEnumeration.commonFamily (A : DiagramClassEnumeration r L E Z₀)
    {t : Y → D.G.affinePoints 𝔸} (ht : TwistRepresentatives Γ ⊤ T.I t)
    (z : Fin (Nat.card (DiagramSurvivors T t)) ≃ DiagramSurvivors T t)
    (Z : DiagramSurvivors T t → J → Additive (lieKernel D.G Ω))
    (hZ : ∀ i,
      let C := transportedClass Γ (lieOrbit T.N Z₀) (t i.val)
      let H := rationalConjugate (twistRationalMap F D.G) T.N (t i.val)
      Function.Injective (Z i) ∧ Set.range (Z i) ⊆ C ∧
        (∀ v ∈ C, ∃ k, ∃ a ∈ H, a • Z i k = v) ∧
        (∀ k k', ∀ a ∈ H, a • Z i k = Z i k' → k = k')) :
    DiagramSurvivingFamily r L E t z Z := by
  apply Classical.choice
  obtain ⟨_, _, _, ⟨S, hS⟩, h⟩ := A.2.2 t ht
  obtain ⟨S', hS', hr⟩ := Unramified.RepresentsTwistedLieClasses.replace
    («Γ» := Γ) (j := twistRationalMap F D.G) (N := T.N) (Z₀ := Z₀) (t := t)
    (S := S) hS Z fun i => (hZ i).2
  obtain ⟨_, _, _, _, h'⟩ := h S' hS'
  obtain ⟨C, hC, hp, hf, hc⟩ := h' z
  let e := fun i => diagramFibreEquiv S' (z i).val (Z (z i)) (hr (z i)) (hZ (z i)).1
  refine ⟨⟨C.reindex e, ?_, hC, fun q => hp (Equiv.sigmaCongrRight e q), ?_⟩⟩
  · let i : Fin (Nat.card (DiagramSurvivors T t)) := ⟨0, C.pos⟩
    have := hf i
    exact Finite.of_equiv _ (e i).symm
  · intro k hk
    have hk' : k ∈ Set.range C.label := by
      obtain ⟨q, hq⟩ := hk
      exact ⟨Equiv.sigmaCongrRight e q, hq⟩
    rw [C.card_reindex e]
    exact hc k hk'

end Common


end Langlands.Endoscopy.Weighted
