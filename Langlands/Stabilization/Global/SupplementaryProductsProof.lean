import Langlands.Stabilization.Global.SupplementaryProducts

/-! # From simultaneous orbit selection to supplementary vanishing -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i r s h m j v w t o p k z y d a₁ b₁ c₁ y₁ n g

namespace PositiveCharacters.LocalRows

private def reindex {I : Type k} {J : Type b₁} (M : LocalRows.{b₁,d,n} J)
    (f : I → J) : LocalRows.{k,d,n} I where
  Orbit := M.Orbit
  trivial := M.trivial
  Std := M.Std
  Triple := M.Triple
  terms l := M.terms (f l)
  standard := M.standard
  orbit := M.orbit
  gamma := M.gamma
  positive := M.positive
  norm := M.norm
  dim := M.dim
  orbitNorm := M.orbitNorm
  orbitDim := M.orbitDim
  lead l := M.lead (f l)
  n l := M.n (f l)
  unit l := M.unit (f l)
  lower l := M.lower (f l)
  pairing := M.pairing
  support := M.support
  identity := M.identity
  first l := M.first (f l)
  occurs l := M.occurs (f l)
  dimension l := M.dimension (f l)

private theorem trivial_first {J : Type b₁} (M : LocalRows.{b₁,d,n} J) (l : J) :
    M.trivial (M.leading l) :=
  (M.identity _ (M.occurs l).2.2 (by rw [(M.occurs l).2.1, M.dimension])).1

end PositiveCharacters.LocalRows

namespace FamilySystem
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a}

namespace PositiveExpansion.Localization
variable {E : PositiveExpansion.{u,i,r,k,z} A}
  (K : Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E)

private theorem finiteBlock (hf : ∀ v, (K.R v).FiniteBlocks) (hp : K.ProductRows)
    (l : K.active) :
    ∃ I : Finset E.I, l.val ∈ I ∧ ∃ ha : ∀ i : ↥I, i.val ∈ K.active,
      ∀ (i : ↥I) a, a ∉ I → K.contribution (K.leading (K.label ⟨i.val, ha i⟩)) a = 0 := by
  choose B hl hc using fun v => hf v (K.leading (K.label l) v)
  let O := Fintype.piFinset B
  let I := insert l.val (O.biUnion fun o => (hp.support o).toFinset)
  have inside (a : E.I) (ha : a ∈ I) :
      ∃ h : a ∈ K.active, K.leading (K.label ⟨a,h⟩) ∈ O := by
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact ⟨l.property, Fintype.mem_piFinset.mpr hl⟩
    obtain ⟨o, ho, ha'⟩ := Finset.mem_biUnion.mp h
    have hn : K.contribution o a ≠ 0 := (hp.support o).mem_toFinset.mp ha'
    by_cases h : a ∈ K.active
    · rw [contribution, dite_eq_left h] at hn
      have he := (mul_ne_zero_iff.mp hn).2
      let x := K.label ⟨a,h⟩
      refine ⟨h, Fintype.mem_piFinset.mpr fun v => ?_⟩
      have hv : (K.R v).entry (o v) (x v) ≠ 0 :=
        fun hz => he (Finset.prod_eq_zero (Finset.mem_univ v) hz)
      obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      split at hterm
      next hvo =>
        exact hc v (x v) j hj (mul_ne_zero_iff.mp hterm).1
          (hvo.symm ▸ Fintype.mem_piFinset.mp ho v)
      next => exact (hterm rfl).elim
    · rw [contribution, dite_eq_right h] at hn
      exact (hn rfl).elim
  choose ha hlead using fun i : ↥I => inside i.val i.property
  refine ⟨I, Finset.mem_insert_self _ _, ha, ?_⟩
  intro i a h
  by_contra hn
  exact h (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨_, hlead i, (hp.support _).mem_toFinset.mpr hn⟩))

end PositiveExpansion.Localization

variable {C : ComponentTerms.{s,h}} {B : SpectralSide.{s,h,m,j} C}
  {P : PlaceExpansion.{s,h,v,w,t,o,p} C} {e : A.E} {q : Place F}
  {Y : AtPlace.{u,i,r,s,h,v,w,t,o,p,y} A e q P}
  {E : Expansion.{u,i,r,s,h,m,j,k,z} A B}

namespace Expansion

private theorem character_symm (E : Expansion A B) (l : E.I) (Z : A.Fam) :
    E.character l (E.families.symm Z) = E.positive.character l Z := by
  rw [character, Equiv.apply_symm_apply]
  rfl

private theorem bound_positive (hb : E.Bounded) : E.positive.Bounded := by
  intro b
  obtain ⟨I, hI⟩ := hb b
  refine ⟨I, ?_⟩
  intro X hX l hl
  have h := hI (E.families.symm X) (by rwa [Equiv.apply_symm_apply]) l hl
  unfold term character at h
  rw [Equiv.apply_symm_apply] at h
  exact h

namespace AtLocalization
variable (H : AtLocalization.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,n} Y E)

private theorem zero_theta (τ : P.T) : P.Θ τ (Y.here.symm 0) = 0 := by
  rw [Y.theta, Equiv.apply_symm_apply]
  have hz : (Y.basis τ).induction.act 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [(Y.basis τ).induction.integrated]
    simp
  simp [LiftedTrace.value, hz, operatorTrace, traceIn]

private theorem extra (hm : ∀ X, Y.test (B.member X) = A.member e (E.families X))
    (U : Finset P.T) :
    ∃ V : ∀ v, Finset (H.K.R v).J, ∀ (l : H.K.active) (X : H.K.Tests) (Z : A.Fam),
      H.K.assemble X Z →
      (∀ v, ∀ j ∈ V v, (H.K.R v).trace j (X v) =
        if (H.K.R v).orbit j = H.K.leading (H.K.label l) v then 1 else 0) →
      ∃ f g, B.member (E.families.symm Z) = P.prod f g ∧
        ∀ τ ∈ U, ¬P.trivialR τ → P.Θ τ f = 0 := by
  by_cases he : e ∈ H.K.U
  · let v : H.K.S := ⟨q, H.place⟩
    let T := U.filter fun τ => ¬P.trivialR τ
    choose j hj htr using fun τ : ↥T => H.supplement he τ.val (Finset.mem_filter.mp τ.property).2
    let J : Finset (H.K.R v).J := T.attach.image j
    let V : ∀ w, Finset (H.K.R w).J := Function.update (fun _ => ∅) v J
    refine ⟨V, ?_⟩
    intro l X Z hZ hsel
    obtain ⟨g, hg⟩ := (hZ.active ⟨e, he⟩).place v
    let f := H.K.target v ⟨e, he⟩ ((X v).val (H.K.loc v ⟨e, he⟩))
    refine ⟨Y.here.symm f, Y.away.symm g, Y.test.injective ?_, ?_⟩
    · rw [hm, Equiv.apply_symm_apply, Y.product, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hg
    intro τ hτ hn
    let a : ↥T := ⟨τ, Finset.mem_filter.mpr ⟨hτ, hn⟩⟩
    obtain ⟨z, hz⟩ := htr a
    have hmem : j a ∈ V v := by
      rw [show V v = J from Function.update_self ..]
      exact Finset.mem_image_of_mem j (Finset.mem_attach _ _)
    have hne : (H.K.R v).orbit (j a) ≠ H.K.leading (H.K.label l) v := by
      intro heq
      apply hj a
      rw [heq, PositiveExpansion.Localization.leading, H.leading]
      exact (H.model v).trivial_first _
    rw [Y.theta, Equiv.apply_symm_apply]
    change (Y.basis a.val).value f = 0
    exact (hz (X v)).trans (by rw [hsel v (j a) hmem, ite_eq_right hne, mul_zero])
  · refine ⟨fun _ => ∅, ?_⟩
    intro _ _ Z hZ _
    refine ⟨Y.here.symm 0, Y.away.symm 0, Y.test.injective ?_, fun τ _ _ => zero_theta τ⟩
    rw [hm, Equiv.apply_symm_apply, hZ.inactive e he, Y.product,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext x
    simp [HeckeData.prodAt, HeckeData.multiplyAt]

private theorem block
    (h : SupplementaryLemmas.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y,d,a₁,b₁,c₁,y₁,n,g})
    (hm : ∀ X, Y.test (B.member X) = A.member e (E.families X))
    (hb : E.Bounded) (U : Finset P.T) (l : H.K.active) :
    ∃ R : E.OrbitBlock P U, l.val ∈ R.indices := by
  have hpos := bound_positive hb
  have hfin := ((h.positive h.leading).2 A E.positive hpos).1
  have hp := (h.rows h.place h.family h.single H.K hpos (fun X => (hfin X).1) H.inputs).1
  obtain ⟨I, hl, ha, hout⟩ := H.K.finiteBlock H.finite hp l
  let idx : ↥I → H.K.active := fun i => ⟨i.val, ha i⟩
  let lead (i : ↥I) := H.K.leading (H.K.label (idx i))
  let T := I.attach.image idx
  obtain ⟨V, hv⟩ := H.extra hm U
  have realization (i : ↥I) : ∃ Z f g, H.K.Realizes (lead i) T Z ∧
      B.member (E.families.symm Z) = P.prod f g ∧ ∀ τ ∈ U, ¬P.trivialR τ → P.Θ τ f = 0 := by
    obtain ⟨_, hs⟩ := h.sections.2 H.K hpos H.inputs hp (lead i)
    obtain ⟨X, Z, hZ, _, hreal, htr⟩ := hs T V
    obtain ⟨f, g, hprod, hz⟩ := hv (idx i) X Z hZ htr
    exact ⟨Z, f, g, hreal, hprod, hz⟩
  choose Z f g hr hprod hz using realization
  let rows (v : H.K.S) := (H.model v).reindex (fun i : ↥I => H.K.label (idx i) v)
  have factors (i a : ↥I) :
      E.character a.val (E.families.symm (Z i)) =
        (∏ v, (rows v).entry ((rows v).leading i) a) * ((1 : ℝ) : ℂ) := by
    refine (character_symm E a.val (Z i)).trans ?_
    rw [Complex.ofReal_one, mul_one]
    apply ((hr i).2.2 (idx a) (Finset.mem_image_of_mem idx (Finset.mem_attach _ _))).trans
    refine Finset.prod_congr rfl fun v _ => ?_
    change (H.K.R v).entry ((H.K.R v).leading (H.K.label (idx i) v)) (H.K.label (idx a) v) = _
    rw [H.entry, H.leading]
    rfl
  have outside (i : ↥I) (a : E.I) (ha : a ∉ I) :
      (E.c a : ℂ) * E.character a (E.families.symm (Z i)) = 0 := by
    rw [character, Equiv.apply_symm_apply]
    exact ((hr i).2.1 a).trans (hout i a ha)
  let R : PositiveCharacters.Products.{k,m,d,n} (Place F) E.character E.c := {
    indices := I
    nonempty := ⟨_, hl⟩
    S := H.K.S
    rows := rows
    test := fun i => E.families.symm (Z i)
    mult := fun _ => 1
    positive := fun _ => one_pos
    factors := factors
    outside := outside }
  let D : E.Distinguished P U R := {
    q := ⟨q, H.place⟩
    here := f
    away := g
    product := hprod
    row := fun τ hτ hn => Or.inl (fun i => hz i τ hτ hn) }
  obtain ⟨M, hi, _⟩ := h.orbits.2.2 E P U R D
  exact ⟨M, hi.symm ▸ (show l.val ∈ R.indices from hl)⟩

end AtLocalization
end Expansion
end FamilySystem

theorem supplementaryProducts : SupplementaryProductsStatement := by
  intro h F _ _ G _ W _ _ D L a C A B P e q Y E hm hb hloc
  have hiso : E.Isolates P := by
    intro U l
    obtain ⟨H, hl⟩ := hloc l
    exact H.block h hm hb U ⟨l, hl⟩
  refine ⟨hiso, ?_⟩
  intro hsurj hp hstd
  apply h.traces h.leading A e q B P E Y hm hsurj hp hb hiso
  intro U τ _
  obtain ⟨_, M, hM⟩ := hstd U
  obtain ⟨f, hf⟩ := (h.standard h.separation h.interpolation M).2.2
    (fun i => Y.basis i.val) hM (fun i => if i.val = τ then 1 else 0)
  exact ⟨f, fun ρ hρ => hf ⟨ρ, hρ⟩⟩

end Langlands.Stabilization.Global
