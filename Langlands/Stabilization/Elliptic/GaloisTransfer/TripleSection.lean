import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficient
import Langlands.Stabilization.Elliptic.GaloisTransfer.CentreModels
import Langlands.Stabilization.Elliptic.DualRealization.Assembly

/-! # A section of the elliptic triples and the regular coefficient -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Coefficient Multiplicative
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]

variable [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

omit [NumberField F] in
/-- An element of the dual group commutes with every element of the centre. -/
theorem commute_of_mem_center {x z : ComplexGL L.n} (hx : x ∈ L.dual)
    (hz : z ∈ Endoscopy.Data.center L) : x * z = z * x :=
  Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hz).2 x hx

/-- Conjugation by `inl x` carries the dual group of one datum into that of another when it
carries the first extension onto the second. -/
theorem conj_mem_dual_iff {A B : GaloisEllipticTriple F L} {x : ComplexGL L.n}
    (hxg : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x) •
      A.D.group = B.D.group) (g : ComplexGL L.n) :
    g ∈ A.D.dual ↔ x * g * x⁻¹ ∈ B.D.dual := by
  change MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) g ∈ A.D.group ↔
    MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) (x * g * x⁻¹) ∈ B.D.group
  rw [← hxg, ← Subgroup.smul_mem_pointwise_smul_iff
    (a := ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) x))
    (S := A.D.group), ConjAct.toConjAct_smul]
  simp only [map_mul, map_inv]

theorem equivalent_refl (A : GaloisEllipticTriple F L) : A.Equivalent A := by
  refine ⟨Iso.refl _, 1, ⟨L.dual.one_mem, by rw [map_one, map_one, one_smul], 1,
    (Endoscopy.Data.center L).one_mem, by simp⟩, fun b => ?_⟩
  refine ⟨b, Iso.refl _, ?_, 1, A.D.dual.one_mem, fun z => ?_⟩
  · change b.inclusion ≫ 𝟙 _ = 𝟙 _ ≫ b.inclusion
    simp
  · dsimp only
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, DualRealization.dualPullback_id]
    group

theorem equivalent_trans {A B C : GaloisEllipticTriple F L} (h₁ : A.Equivalent B)
    (h₂ : B.Equivalent C) : A.Equivalent C := by
  obtain ⟨e, x, ⟨hx, hxg, z, hz, hzs⟩, hT⟩ := h₁
  obtain ⟨e', x', ⟨hx', hxg', z', hz', hzs'⟩, hT'⟩ := h₂
  refine ⟨e ≪≫ e', x' * x, ⟨L.dual.mul_mem hx' hx, ?_, z * z',
    (Endoscopy.Data.center L).mul_mem hz hz', ?_⟩, fun b => ?_⟩
  · rw [map_mul, map_mul, mul_smul, hxg, hxg']
  · have hzc : x' * z * x'⁻¹ = z := by
      rw [commute_of_mem_center hx' hz, mul_inv_cancel_right]
    calc x' * x * A.D.s * (x' * x)⁻¹ = x' * (x * A.D.s * x⁻¹) * x'⁻¹ := by group
      _ = x' * (z * B.D.s) * x'⁻¹ := by rw [hzs]
      _ = (x' * z * x'⁻¹) * (x' * B.D.s * x'⁻¹) := by group
      _ = z * (z' * C.D.s) := by rw [hzc, hzs']
      _ = z * z' * C.D.s := by group
  · obtain ⟨c, f, hf, y, hy, hyz⟩ := hT b
    obtain ⟨d, f', hf', y', hy', hyz'⟩ := hT' c
    refine ⟨d, f ≪≫ f', ?_, y' * (x' * y * x'⁻¹),
      C.D.dual.mul_mem hy' ((conj_mem_dual_iff hxg' y).mp hy), fun w => ?_⟩
    · rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hf, Category.assoc, hf']
      rfl
    · have h1 := hyz (dualPullback c d
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f'.hom) w)
      have h2 := hyz' w
      dsimp only at h1 h2 ⊢
      rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, ← DualRealization.dualPullback_comp b c d, ← h2, ← h1]
      group

theorem equivalent_symm {A B : GaloisEllipticTriple F L} (h : A.Equivalent B) :
    B.Equivalent A := by
  obtain ⟨e, x, ⟨hx, hxg, z, hz, hzs⟩, hT⟩ := h
  have hxg_inv : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F)
      x⁻¹) • B.D.group = A.D.group := by
    rw [← hxg, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_smul]
  refine ⟨e.symm, x⁻¹, ⟨L.dual.inv_mem hx, hxg_inv, z⁻¹,
    (Endoscopy.Data.center L).inv_mem hz, ?_⟩, ?_⟩
  · have hc : Commute x z := commute_of_mem_center hx hz
    have hs : B.D.s = z⁻¹ * (x * A.D.s * x⁻¹) := by rw [hzs]; group
    rw [hs]
    calc x⁻¹ * (z⁻¹ * (x * A.D.s * x⁻¹)) * x⁻¹⁻¹ = x⁻¹ * z⁻¹ * x * A.D.s := by group
      _ = z⁻¹ * A.D.s := by rw [hc.inv_inv.eq, inv_mul_cancel_right]
  · have hB : IsConnectedReductive B.H := B.quasiSplit.isConnectedReductive
    obtain ⟨a'⟩ := nonempty_choice F A.H A.quasiSplit.isConnectedReductive
    obtain ⟨c, f, hf, y, hy, hyz⟩ := hT a'
    have hτ : c.inclusion ≫ e.symm.hom =
        CommGroupScheme.groupHom f.symm.hom ≫ a'.inclusion := by
      have h1 : CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom f.hom = 𝟙 _ := by
        change CommGroupScheme.groupHom (f.inv ≫ f.hom) = _
        rw [f.inv_hom_id]
        rfl
      have h2 : CommGroupScheme.groupHom f.inv ≫ a'.inclusion ≫ e.hom = c.inclusion := by
        rw [hf, ← Category.assoc, h1, Category.id_comp]
      simp only [Iso.symm_hom]
      rw [← h2]
      simp
    have hx' : ∀ g, g ∈ (⟨L.n, B.galoisGroup, B.connected⟩ :
        MatrixLGroup Gal(AlgebraicClosure F/F)).dual ↔
        x⁻¹ * g * x⁻¹⁻¹ ∈ (⟨L.n, A.galoisGroup, A.connected⟩ :
          MatrixLGroup Gal(AlgebraicClosure F/F)).dual := by
      intro g
      rw [A.dual_eq, B.dual_eq]
      exact conj_mem_dual_iff hxg_inv g
    have hA₁ : (y * x)⁻¹ * x⁻¹⁻¹ ∈ (⟨L.n, A.galoisGroup, A.connected⟩ :
        MatrixLGroup Gal(AlgebraicClosure F/F)).dual := by
      rw [A.dual_eq, show (y * x)⁻¹ * x⁻¹⁻¹ = x⁻¹ * y⁻¹ * x⁻¹⁻¹ by group]
      exact (conj_mem_dual_iff hxg_inv y⁻¹).mp (B.D.dual.inv_mem hy)
    have hj : ∀ w', (y * x)⁻¹ * B.model.embed c (dualPullback c a'
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.symm.hom)
          w') * ((y * x)⁻¹)⁻¹ = A.model.embed a' w' := by
      intro w'
      have h := hyz (dualPullback c a'
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.symm.hom) w')
      dsimp only at h
      simp only [Iso.symm_hom] at h ⊢
      rw [DualRealization.dualPullback_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, DualRealization.dualPullback_id] at h
      rw [← h]
      group
    have R := DualRealization.torusRealization_of_comparison hB B.model A.model e.symm x⁻¹ hx'
      c a' f.symm hτ (y * x)⁻¹ hA₁ hj
    intro b
    obtain ⟨d, f₁, hf₁, y₁, hy₁, hyz₁⟩ := R b
    exact ⟨d, f₁, hf₁, y₁, A.dual_eq ▸ hy₁, hyz₁⟩

/-- Equivalence of elliptic triples. -/
abbrev tripleSetoid : Setoid (GaloisEllipticTriple F L) where
  r A B := A.Equivalent B
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

attribute [local instance] tripleSetoid

/-- The representatives `Quotient.out` of the equivalence classes, with given coordinates. -/
def tripleSection (C : ∀ A : GaloisEllipticTriple F L, A.D.Coordinates) :
    TripleSection F L where
  reps := Set.range fun q : Quotient (tripleSetoid (F := F) (L := L)) => q.out
  unique A := by
    refine ⟨⟨(⟦A⟧ : Quotient (tripleSetoid (F := F) (L := L))).out, ⟨_, rfl⟩⟩,
      equivalent_symm (Quotient.mk_out A), ?_⟩
    rintro ⟨B, q, rfl⟩ hB
    apply Subtype.ext
    change q.out = (⟦A⟧ : Quotient (tripleSetoid (F := F) (L := L))).out
    have hq : q = ⟦A⟧ := (Quotient.out_eq q).symm.trans (Quotient.sound hB).symm
    rw [hq]
  coeff A := C A.val

/-- Given a dual model of some connected reductive group with L-group `L`, the elliptic
triples have a section with coordinates. -/
theorem nonempty_tripleSection {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : DualModel F G L) (hG : IsConnectedReductive G) (a : Choice F G) :
    Nonempty (TripleSection F L) :=
  ⟨tripleSection fun A => Classical.choice (triple_coefficient M hG a A).1⟩

/-- The regular coefficient statement follows from the agreement of the relative Tamagawa
factors of the quasi-split inner form and of the group, which is a clause of
`RegularInnerFormStatement`. -/
theorem regularCoefficient_of_groupTau
    (h : ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (S : RegularSetting F G) (b : Choice F S.J), groupTau b = groupTau S.a) :
    RegularCoefficientStatement := by
  intro F _ _ G S L hM
  obtain ⟨M⟩ := hM
  have hJ : IsConnectedReductive S.J := S.quasi.isConnectedReductive
  obtain ⟨aJ⟩ := nonempty_choice F S.J hJ
  have htau : groupTau aJ = groupTau S.a := h S aJ
  refine ⟨nonempty_tripleSection M hJ aJ, fun A => ?_⟩
  obtain ⟨hne, hall⟩ := triple_coefficient M hJ aJ A
  refine ⟨hne, fun C b => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall C b
  rw [htau] at h1 h3 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem regularCoefficient_of_regularInnerForm (hR : RegularInnerFormStatement) :
    RegularCoefficientStatement :=
  regularCoefficient_of_groupTau fun S b => ((hR.2 S).1 b).2

end Langlands.Stabilization.Elliptic.GaloisTransfer
