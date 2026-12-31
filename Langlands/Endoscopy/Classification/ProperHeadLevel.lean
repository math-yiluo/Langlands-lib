import Langlands.Endoscopy.Classification.ProperHeadWords
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Group.GL.CartanProof

/-! # Finitely generated detecting levels in general linear coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup.MatrixLevel
open Langlands.GeneralLinear Langlands.Conductor Hecke
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe g f r

variable {n : ℕ}

/-- The full dominant cone allows both signs of the determinant valuation. -/
def steps (n : ℕ) : Set (Fin n → ℤ) :=
  {b | Antitone b ∧ ∀ i, -1 ≤ b i ∧ b i ≤ 1}

theorem steps_finite : (steps n).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-1 : ℤ) 1)
    fun _ => Set.finite_Icc _ _).subset ?_
  exact fun _ hb i _ => hb.2 i

private def digit (z : ℤ) : ℤ := if z < 0 then -1 else if z = 0 then 0 else 1

private theorem dominant_induction (P : (Fin n → ℤ) → Prop)
    (h0 : P 0) (hs : ∀ b ∈ steps n, P b)
    (ha : ∀ a b, P a → P b → P (a+b)) (a : Fin n → ℤ) (h : Antitone a) : P a := by
  have aux : ∀ m : ℕ, ∀ b : Fin n → ℤ, Antitone b → (∀ i, (b i).natAbs ≤ m) → P b := by
    intro m
    induction m with
    | zero =>
      intro b _ hb
      have e : b = 0 := funext fun i => by have := hb i; change b i = 0; omega
      exact e.symm ▸ h0
    | succ m ih =>
      intro b hmono hb
      let c := digit ∘ b
      have hc : c ∈ steps n := by
        constructor
        · intro i j hij
          have := hmono hij
          change digit (b j) ≤ digit (b i)
          unfold digit
          split_ifs <;> omega
        intro i
        change -1 ≤ digit (b i) ∧ digit (b i) ≤ 1
        unfold digit
        split_ifs <;> omega
      have hbc : Antitone (b - c) := by
        intro i j hij
        have := hmono hij
        change b j - digit (b j) ≤ b i - digit (b i)
        unfold digit
        split_ifs <;> omega
      have hm : ∀ i, ((b - c) i).natAbs ≤ m := by
        intro i
        have := hb i
        change (b i - digit (b i)).natAbs ≤ m
        unfold digit
        split_ifs <;> omega
      simpa only [sub_add_cancel] using ha _ _ (ih _ hbc hm) (hs c hc)
  exact aux (Finset.univ.sup fun i => (a i).natAbs) a h fun i =>
    Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_univ i)

variable {k : Type f} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {L : LocalGroup.{g}}
    (ι : L.X ≃ₜ* Langlands.GeneralLinear n k)

/-- Pull the principal congruence subgroup back through the matrix identification. -/
def principal (a : ℕ) : OpenSubgroup L.X where
  toSubgroup := (rankPrincipalLevel k n a).comap ι.toMulEquiv.toMonoidHom
  isOpen' := (isOpen_rankPrincipalLevel k n a).preimage ι.continuous

theorem compact (a : ℕ) : IsCompact (principal ι a : Set L.X) :=
  ι.toHomeomorph.isCompact_preimage.mpr (isCompact_rankPrincipalLevel k n a)

theorem cofinal (U : OpenSubgroup L.X) : ∃ a : ℕ, 0 < a ∧ principal ι a ≤ U := by
  have hu : ι.symm ⁻¹' (U : Set L.X) ∈ nhds (1 : Langlands.GeneralLinear n k) :=
    (U.isOpen.preimage ι.symm.continuous).mem_nhds (by simp)
  obtain ⟨a,ha,h⟩ := exists_pos_rankPrincipalLevel_subset k n hu
  refine ⟨a,ha,fun g hg => ?_⟩
  have he : ι.symm (ι g) ∈ U := h (show ι g ∈ rankPrincipalLevel k n a from hg)
  simpa using he

theorem sandwich {a : ℕ} (ha : 0 < a) :
    Nonempty (FixedLevelSandwich L.haar (principal ι a) (compact ι a)) := by
  obtain ⟨ϖ,hϖ⟩ := Iwasawa.exists_isUniformizingElement k
  let Γ := (Iwasawa.integralRange (ValuativeRel.valuation k) n).comap ι.toMulEquiv.toMonoidHom
  have hc : IsCompact (Γ : Set L.X) :=
    ι.toHomeomorph.isCompact_preimage.mpr (isCompact_integralRange k n)
  have hn : Γ ≤ Subgroup.normalizer ((principal ι a).toSubgroup : Set L.X) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    change ι x ∈ rankPrincipalLevel k n a ↔ ι (g * x * g⁻¹) ∈ rankPrincipalLevel k n a
    rw [map_mul,map_mul,map_inv]
    exact (conj_mem_rankPrincipalLevel_iff (γ := ι g) hg _).symm
  let M : Submonoid L.X :=
    { carrier := {x | ∃ b : Fin n → ℤ, Antitone b ∧ ι x = Iwasawa.torus ϖ b}
      one_mem' := ⟨0,antitone_const,by rw [map_one,torus_zero]⟩
      mul_mem' := by
        rintro x y ⟨b,hb,hx⟩ ⟨c,hc',hy⟩
        exact ⟨b+c,hb.add hc',by rw [map_mul,hx,hy,torus_add]⟩ }
  have hm : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ principal ι a,
      x * z * y ∈ TestFunction.doubleCosetSet (principal ι a) (x*y) := by
    rintro x ⟨b,hb,hx⟩ y ⟨c,hc',hy⟩ z hz
    obtain ⟨u,hu,v,hv,e⟩ := exists_dominant_sandwich ha hϖ.1.le hb hc' (g := ι z) hz
    apply (TestFunction.mem_doubleCosetSet _ _ _).mpr
    refine ⟨ι.symm u,?_,ι.symm v,?_,ι.injective ?_⟩
    · change ι (ι.symm u) ∈ rankPrincipalLevel k n a
      simpa using hu
    · change ι (ι.symm v) ∈ rankPrincipalLevel k n a
      simpa using hv
    simp only [map_mul,ContinuousMulEquiv.apply_symm_apply,hx,hy]
    exact e
  have : Finite (steps n) := steps_finite
  obtain ⟨l,⟨e⟩⟩ := Finite.exists_equiv_fin (steps n)
  let t := fun b : Fin n → ℤ => ι.symm (Iwasawa.torus ϖ b)
  let D : Fin l → L.X := fun j => t (e.symm j).val
  have hD : ∀ j, D j ∈ M := fun j =>
    ⟨_,(e.symm j).property.1,ι.apply_symm_apply _⟩
  have hcomm : ∀ i j, Commute (D i) (D j) := fun i j =>
    (torus_commute ϖ (e.symm i).val (e.symm j).val).map ι.symm.toMulEquiv.toMonoidHom
  have ht : ∀ b, Antitone b → t b ∈ Submonoid.closure (Set.range D) := by
    apply dominant_induction (P := fun b => t b ∈ Submonoid.closure (Set.range D))
    · simp [t,torus_zero]
    · intro b hb
      apply Submonoid.subset_closure
      exact ⟨e ⟨b,hb⟩,by simp [D]⟩
    intro b c hb hc'
    have he : t (b+c) = t b * t c := by simp only [t,torus_add,map_mul]
    rw [he]
    exact mul_mem hb hc'
  have hd : ∀ g : L.X, ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ m ∈ Submonoid.closure (Set.range D),
      g = γ * m * γ' := by
    intro g
    obtain ⟨b,hb,x,hx,y,hy,hg⟩ := Cartan.exists_cartan hϖ n (ι g)
    refine ⟨ι.symm x,?_,ι.symm y,?_,t b,ht b hb,ι.injective ?_⟩
    · change ι (ι.symm x) ∈ Iwasawa.integralRange (ValuativeRel.valuation k) n
      simpa using hx
    · change ι (ι.symm y) ∈ Iwasawa.integralRange (ValuativeRel.valuation k) n
      simpa using hy
    simpa only [map_mul,t,ContinuousMulEquiv.apply_symm_apply] using hg
  obtain ⟨q,x,s,hs,hspan⟩ := HeckeAlgebra.Corner.exists_sandwich_of_decomposition
    (principal ι a) (compact ι a) L.haar Γ hc hn M hm D hD hcomm hd
  exact ⟨q,l,x,s,hs,hspan⟩

include ι in
theorem detecting_generators (d : L.Irr.{g,r}) : ∃ P : DetectingLevel d, Nonempty P.Generators := by
  obtain ⟨U⟩ := detectingLevel_nonempty d
  obtain ⟨a,ha,hle⟩ := cofinal ι U.K
  have hv : fixedVectors (L.model d).representation (principal ι a).toSubgroup ≠ ⊥ := by
    have h : fixedVectors (L.model d).representation U.K.toSubgroup ≤
        fixedVectors (L.model d).representation (principal ι a).toSubgroup :=
      fun _ hx g => hx ⟨g,hle g.property⟩
    exact fun e => U.visible (bot_unique (h.trans_eq e))
  let P : DetectingLevel d := ⟨principal ι a,compact ι a,hv⟩
  exact ⟨P,P.generators_of_sandwich (sandwich ι ha).some⟩

end Langlands.Endoscopy.Classification.LocalGroup.MatrixLevel
