import Langlands.Endoscopy.Rigid.Global.GeometricNormExtension
import Langlands.Endoscopy.Rigid.Global.LatticeNormDescent
import Langlands.Endoscopy.Rigid.Global.SmallClassNorm
import Langlands.Endoscopy.Rigid.Global.ClosedClassExtensions

/-! # Removing lattice norm corrections over all splitting fields -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open LevelFirst Langlands.Global Langlands.ClassFieldTheory.Global
open scoped _root_.Topology

universe u v w

section Approximation

variable {X : Type u} [AddCommGroup X] {D : Type v} [CommGroup D]
  {I : Type w} [Fintype I] (b : Module.Basis I ℤ X)

private theorem basis_eval (v : Multiplicative X →* D) :
    basisProduct b (fun j => v (.ofAdd (b j))) = fun x => v (.ofAdd x) := by
  let p : equivMaps (1 : Unit →* Module.End ℤ X) (fun _ => MonoidHom.id D) :=
    ⟨fun x => v (.ofAdd x), map_one v, fun x y => map_mul v (.ofAdd x) (.ofAdd y), fun _ _ => rfl⟩
  exact basisProduct_eval b p

private theorem basis_pow (a : I → D) (n : ℕ) :
    basisProduct b (a ^ n) = (basisProduct b a) ^ n := by
  let f : (I → D) →* (X → D) := MonoidHom.mk' (basisProduct b) (by
    intro x y
    funext z
    simp only [basisProduct, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib])
  exact map_pow f a n

variable [TopologicalSpace D] [IsTopologicalGroup D]

/-- Closedness and the power condition allow removal of corrections which are
arbitrarily small modulo powers on each basis vector. -/
private theorem remove_corrections (N : (X → D) →* (X → D)) (hc : Continuous N)
    (S : Subgroup (X → D)) (hS : IsClosed (S : Set (X → D))) (n : ℕ)
    (hn : ∀ a : I → D, N (basisProduct b a) ^ n ∈ S) (p : X → D)
    (h : ∀ U ∈ 𝓝 (1 : D), ∃ v : Multiplicative X →* D,
      p / N (fun x => v (.ofAdd x)) ∈ S ∧ ∀ x : X, ∃ a, v (.ofAdd x) / a ^ n ∈ U) : p ∈ S := by
  classical
  let f (a : I → D) := p / N (basisProduct b a)
  have hf : Continuous f := continuous_const.div' (hc.comp (continuous_pi (continuous_basisProduct b)))
  have he : f 1 = p := by
    have : basisProduct b (1 : I → D) = 1 := by ext; simp [basisProduct]
    rw [show f 1 = p / N (basisProduct b 1) from rfl, this, map_one, div_one]
  by_contra hp
  have ho := hS.isOpen_compl.preimage hf
  have ho1 : (1 : I → D) ∈ f ⁻¹' (S : Set (X → D))ᶜ := by simpa [he] using hp
  obtain ⟨J, V, hV, hJV⟩ := isOpen_pi_iff.mp ho 1 ho1
  let U := ⋂ j ∈ J, V j
  have hU : U ∈ 𝓝 (1 : D) := (Filter.biInter_mem (Finset.finite_toSet J)).mpr fun j hj =>
    (hV j hj).1.mem_nhds (hV j hj).2
  obtain ⟨v, hv, hu⟩ := h U hU
  choose a ha using fun j => hu (b j)
  let c := fun j => v (.ofAdd (b j))
  have hsmall : c / a ^ n ∈ Set.pi (J : Set I) V :=
    fun j hj => Set.mem_iInter₂.mp (ha j) j hj
  apply hJV hsmall
  change p / N (basisProduct b (c / a ^ n)) ∈ S
  rw [show basisProduct b (c / a ^ n) = basisProduct b c / basisProduct b (a ^ n) from
    funext (basisProduct_div b _ _), basis_pow, map_div, map_pow, div_div_eq_mul_div]
  rw [mul_div_right_comm]
  unfold c
  rw [basis_eval]
  exact S.mul_mem hv (hn a)

end Approximation

variable {F : Type u} [Field F] [NumberField F]
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
  {X : Type u} [AddCommGroup X] (A : Gal(AlgebraicClosure F/F) →* Module.End ℤ X)

local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem descend_map (ha : ∀ g ∈ E.fixingSubgroup, A g = 1)
    (p : Multiplicative X →* ClassGroup F)
    (hp : ∀ g x, p (.ofAdd (A g x)) = actCl g (p (.ofAdd x))) :
    ∃ q : equivMaps (D := IdeleClasses E) A (classAction E),
      ∀ x, upClass E (q.val x) = p (.ofAdd x) := by
  have h (x : X) : ∃ a, upClass E a = p (.ofAdd x) := by
    apply exists_upClass
    intro g hg
    rw [← hp, ha g hg]
    rfl
  choose q hq using h
  refine ⟨⟨q, ?_, fun x y => ?_, fun g x => ?_⟩, hq⟩
  · apply upClass_injective E
    rw [hq, map_one, ofAdd_zero, map_one]
  · apply upClass_injective E
    rw [hq, map_mul, hq, hq, ofAdd_add, map_mul]
  · apply upClass_injective E
    rw [upClass_action, hq, hq, hp]

private theorem norm_power {Y : Type u} [AddCommGroup Y] (B : Γ →* Module.End ℤ Y)
    (i : X →ₗ[ℤ] Y) (hi : Function.Injective i) (hai : ∀ g x, i (A g x) = B g (i x))
    {n : ℕ} (hn : ∀ y, ∃ x, i x = n • y) (ha : ∀ g ∈ E.fixingSubgroup, A g = 1)
    {I : Type u} [Fintype I] (b : Module.Basis I ℤ X) (a : I → IdeleClasses E) :
    splitNorm E A (basisProduct b a) ^ n ∈ extensions (D := IdeleClasses E) i B (classAction E) := by
  refine pow_mem_extensions i B (classAction E) A hi hai hn
    ⟨splitNorm E A (basisProduct b a), ?_, ?_, splitNorm_equivariant E A ha _⟩
  · simp [splitNorm, basisProduct_zero]
  · intro x y
    simp only [splitNorm, map_add, basisProduct_add, map_mul, Finset.prod_mul_distrib]

set_option maxHeartbeats 700000 in
theorem geometricNormExtension : GeometricNormExtensionStatement.{u} := by
  intro F _ _ X Y _ _ _ _ _ _ A B i hi hai hn E _ _ hE p hp h
  obtain ⟨n, hn, hr⟩ := hn
  have ha := fun g hg => (hE g hg).1
  have hb := fun g hg => (hE g hg).2
  obtain ⟨q, hq⟩ := descend_map E A ha p hp
  let S := extensions (D := IdeleClasses E) i B (classAction E)
  let N : (X → IdeleClasses E) →* (X → IdeleClasses E) :=
    MonoidHom.mk' (splitNorm E A) (by
      intro v w
      funext x
      simp only [splitNorm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have hm : q.val ∈ S := by
    apply remove_corrections (Module.Free.chooseBasis ℤ X) N (continuous_splitNorm E A) S
      (isClosed_class_extensions E i B hn hr) n (norm_power E A B i hi hai hr ha _)
    intro U hU
    obtain ⟨L, hL, hg, hAL, ht, hΩ, hsmall⟩ := smallClassNorm F E n hn U hU
    have hle : E ≤ L := by
      intro x hx
      let y : E := ⟨x,hx⟩
      have he : (algebraMap E L y).val = x :=
        (IsScalarTower.algebraMap_apply E L (AlgebraicClosure F) y).symm
      exact he ▸ (algebraMap E L y).property
    obtain ⟨A', f, v, hA', hf, hv⟩ := h L hle
    obtain ⟨r, hr'⟩ := descend_map E B hb f hf
    let w := (AdelicFunctoriality.ideleClassNorm (K := E) (L := L)).toMonoidHom.comp v
    refine ⟨w, ?_, fun x => hsmall (v (.ofAdd x))⟩
    rw [mem_extensions_iff]
    refine ⟨r, fun x => ?_⟩
    apply upClass_injective E
    rw [Pi.div_apply, map_div, hr', hq, hv, upClass_latticeClassNorm E A L ha A' hA']
    exact (mul_div_cancel_right _ _).symm
  obtain ⟨f, hf⟩ := (mem_extensions_iff _ _ _ _).mp hm
  refine ⟨(upClass E).comp (equivMaps.hom (D := IdeleClasses E) f), fun g y => ?_, fun x => ?_⟩
  · change upClass E (f.val (B g y)) = actCl g (upClass E (f.val y))
    rw [equivMaps.act, upClass_action]
  · exact (congrArg (upClass E) (hf x)).trans (hq x)

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
