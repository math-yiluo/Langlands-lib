import Langlands.Stabilization.Elliptic.DualModel
import Langlands.Stabilization.Elliptic.DualModel.LGroup
import Langlands.Endoscopy.LocalDuality.DualTorusConjugacyProof
import Langlands.GroupScheme.Reductive.StarActionContinuityProof

/-! # Dual torus embeddings for all maximal tori over the number field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.LocalDuality

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (a₀ : Choice F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Galois pinning data with the torus of a choice. -/
def pin (a : Choice F G) : GaloisPinningData F K G :=
  maximalPinning F K a.torus a.isMaximal.1 G hG a.inclusion a.isMaximal

/-- The based datum used to build the dual group. -/
abbrev baseDatum : BasedDatum.{0,0,0} := pinningDatum (pin hG a₀)

/-- The star action on the base datum. -/
def star : Γ →* basedAutomorphisms (baseDatum hG a₀).datum (baseDatum hG a₀).base :=
  pinningStar (pin hG a₀)

theorem exists_open_le_ker_star :
    ∃ H : Subgroup Γ, IsOpen (H : Set Γ) ∧ H.FiniteIndex ∧ H ≤ (star hG a₀).ker := by
  obtain ⟨L', hL', hL⟩ := starActionContinuity F K G (pin hG a₀)
  refine ⟨L'.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen L', ?_, ?_⟩
  · constructor
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  · intro σ hσ
    exact (hL σ fun x hx => (IntermediateField.mem_fixingSubgroup_iff L' σ).mp hσ x hx).2

instance finite_star_range : Finite (star hG a₀).range := by
  obtain ⟨H, -, hH, hle⟩ := exists_open_le_ker_star hG a₀
  have : (star hG a₀).ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (star hG a₀)).toEquiv

instance : Fintype (star hG a₀).range := Fintype.ofFinite _

instance : DecidableEq (star hG a₀).range := Classical.decEq _

/-- The finite group of outer automorphisms through which the Galois group acts. -/
abbrev outer := (star hG a₀).range

/-- Its inclusion into the based automorphisms. -/
abbrev outerIncl : outer hG a₀ →* basedAutomorphisms (baseDatum hG a₀).datum (baseDatum hG a₀).base :=
  (outer hG a₀).subtype

/-- The Galois group onto the finite outer group. -/
abbrev outerProj : Γ →* outer hG a₀ := (star hG a₀).rangeRestrict

/-- The matrix L-group. -/
abbrev theLGroup : MatrixLGroup Γ := lgroup (baseDatum hG a₀) (outerIncl hG a₀) (outerProj hG a₀)

theorem theLGroup_dual :
    (theLGroup hG a₀).dual = (rep (baseDatum hG a₀) (outerIncl hG a₀)).range :=
  lgroup_dual _ _ _

/-- Geometric conjugation from the base torus to the torus of a choice, with the induced
equivalence of based root data intertwining the star actions. -/
structure Transport (a : Choice F G) where
  g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
    ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X
  iso : (pin hG a₀).toSplitPinning.torus ≅ (pin hG a).toSplitPinning.torus
  equiv : RootPairing.Equiv (pin hG a₀).toSplitPinning.rootDatum (pin hG a).toSplitPinning.rootDatum
  conj : (pin hG a₀).toSplitPinning.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom =
    CommGroupScheme.groupHom iso.hom ≫ (pin hG a).toSplitPinning.inclusion
  weight : ⇑equiv.weightMap = ⇑(characterLattice.congr iso)
  base : ∀ i, i ∈ (pin hG a₀).toSplitPinning.base.support ↔
    equiv.indexEquiv i ∈ (pin hG a).toSplitPinning.base.support
  star : ∀ σ : Γ, RootPairing.Equiv.comp equiv ((pin hG a₀).starAction σ).val =
    RootPairing.Equiv.comp ((pin hG a).starAction σ).val equiv

/-- A chosen transport. -/
def transport (a : Choice F G) : Transport hG a₀ a :=
  Classical.choice (by
    obtain ⟨g, φ, e, h1, h2, h3, h4⟩ :=
      StarActionIndependence.starActionIndependence F K G (pin hG a₀) (pin hG a)
    exact ⟨⟨g, φ, e, h1, h2, h3, h4⟩⟩)

/-- The identification of dual tori induced by the transport. -/
def dualTransport (a : Choice F G) : TorusDualPoints a ≃* DualTorus (baseDatum hG a₀) where
  toFun z := z.comp (transport hG a₀ a).equiv.coweightEquiv.symm.toAddMonoidHom.toMultiplicative
  invFun y := y.comp (transport hG a₀ a).equiv.coweightEquiv.toAddMonoidHom.toMultiplicative
  left_inv z := MonoidHom.ext fun x => by
    change z (Multiplicative.ofAdd ((transport hG a₀ a).equiv.coweightEquiv.symm
      ((transport hG a₀ a).equiv.coweightEquiv (Multiplicative.toAdd x)))) = z x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  right_inv y := MonoidHom.ext fun x => by
    change y (Multiplicative.ofAdd ((transport hG a₀ a).equiv.coweightEquiv
      ((transport hG a₀ a).equiv.coweightEquiv.symm (Multiplicative.toAdd x)))) = y x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  map_mul' _ _ := rfl

theorem dualTransport_apply (a : Choice F G) (z : TorusDualPoints a) (ν : a₀.lattice K) :
    dualTransport hG a₀ a z (Multiplicative.ofAdd ν) =
      z (Multiplicative.ofAdd ((transport hG a₀ a).equiv.coweightEquiv.symm ν)) := rfl

theorem apply_eq_dualTransport (a : Choice F G) (z : TorusDualPoints a) (x : a.lattice K) :
    z (Multiplicative.ofAdd x) =
      dualTransport hG a₀ a z (Multiplicative.ofAdd ((transport hG a₀ a).equiv.coweightEquiv x)) := by
  rw [dualTransport_apply, LinearEquiv.symm_apply_apply]

/-- The embedding of the dual torus of a choice. -/
def embed (a : Choice F G) : TorusDualPoints a →* ComplexGL (theLGroup hG a₀).n :=
  (rep (baseDatum hG a₀) (outerIncl hG a₀)).comp
    ((dualSection (baseDatum hG a₀)).comp (dualTransport hG a₀ a).toMonoidHom)

theorem embed_apply (a : Choice F G) (z : TorusDualPoints a) :
    embed hG a₀ a z = rep (baseDatum hG a₀) (outerIncl hG a₀)
      (dualSection (baseDatum hG a₀) (dualTransport hG a₀ a z)) := rfl

theorem embed_injective (a : Choice F G) : Function.Injective (embed hG a₀ a) :=
  (rep_injective _ _).comp ((dualSection_injective _).comp (dualTransport hG a₀ a).injective)

theorem embed_range (a : Choice F G) :
    (embed hG a₀ a).range =
      ((rep (baseDatum hG a₀) (outerIncl hG a₀)).comp (dualSection (baseDatum hG a₀))).range := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨dualTransport hG a₀ a z, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(dualTransport hG a₀ a).symm y, ?_⟩
    rw [embed_apply, MulEquiv.apply_symm_apply]
    rfl

theorem embed_range_le (a : Choice F G) : (embed hG a₀ a).range ≤ (theLGroup hG a₀).dual := by
  rw [theLGroup_dual]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, rfl⟩

theorem embed_diagonal (a : Choice F G) :
    ∃ (p : ComplexGL (theLGroup hG a₀).n) (w : Fin (theLGroup hG a₀).n → a.lattice K), ∀ z,
      (p * embed hG a₀ a z * p⁻¹).val =
        Matrix.diagonal (fun i => (z (Multiplicative.ofAdd (w i)) : ℂ)) := by
  refine ⟨1, fun i => (transport hG a₀ a).equiv.coweightEquiv.symm
    (torusWeight (baseDatum hG a₀) (outerIncl hG a₀) i), fun z => ?_⟩
  rw [one_mul, inv_one, mul_one, embed_apply, rep_dualSection_val]
  rfl

theorem embed_centralizer (a : Choice F G) :
    (theLGroup hG a₀).dual ⊓
        Subgroup.centralizer ((embed hG a₀ a).range : Set (ComplexGL (theLGroup hG a₀).n)) =
      (embed hG a₀ a).range := by
  rw [embed_range, theLGroup_dual]
  exact rep_range_inf_centralizer _ _

theorem coweightEquiv_mem_range_coroot {J₁ J₂ M N M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M₂] [AddCommGroup N₂] {P : RootPairing J₁ ℤ M N} {Q : RootPairing J₂ ℤ M₂ N₂}
    (e : RootPairing.Equiv P Q) (x : N₂) :
    e.coweightEquiv x ∈ Set.range P.coroot ↔ x ∈ Set.range Q.coroot := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨e.indexEquiv i, e.coweightEquiv.injective ?_⟩
    rw [← hi, RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
      Equiv.symm_apply_apply]
  · rintro ⟨j, rfl⟩
    exact ⟨e.indexEquiv.symm j, by
      rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply]⟩

theorem isDualRoot_embed_iff (a : Choice F G) (x : a.lattice K) :
    IsDualRoot a (theLGroup hG a₀) (embed hG a₀ a) x ↔
      (transport hG a₀ a).equiv.coweightEquiv x ∈ Set.range (baseDatum hG a₀).datum.coroot := by
  rw [← isDualRoot_iff (baseDatum hG a₀) (outerIncl hG a₀)]
  unfold IsDualRoot
  rw [theLGroup_dual]
  refine and_congr (LinearEquiv.map_ne_zero_iff _).symm (exists_congr fun u => ?_)
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor
  · intro h y r
    have := h ((dualTransport hG a₀ a).symm y) r
    rwa [embed_apply, MulEquiv.apply_symm_apply, apply_eq_dualTransport hG a₀ a _ x,
      MulEquiv.apply_symm_apply] at this
  · intro h z r
    rw [embed_apply, apply_eq_dualTransport hG a₀ a z x]
    exact h _ r

theorem embed_coroots (a : Choice F G) :
    Set.range (pin hG a).rootDatum.coroot =
      {x | IsDualRoot a (theLGroup hG a₀) (embed hG a₀ a) x} := by
  ext x
  change x ∈ Set.range _ ↔ IsDualRoot a (theLGroup hG a₀) (embed hG a₀ a) x
  rw [isDualRoot_embed_iff]
  exact (coweightEquiv_mem_range_coroot (transport hG a₀ a).equiv x).symm

section Galois

theorem coweightEquiv_comp_apply {J₁ J₂ J₃ M₁ N₁ M₂ N₂ M₃ N₃ : Type*} [AddCommGroup M₁]
    [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂] [AddCommGroup M₃] [AddCommGroup N₃]
    {P₁ : RootPairing J₁ ℤ M₁ N₁} {P₂ : RootPairing J₂ ℤ M₂ N₂} {P₃ : RootPairing J₃ ℤ M₃ N₃}
    (g : RootPairing.Equiv P₂ P₃) (f : RootPairing.Equiv P₁ P₂) (ν : N₃) :
    (RootPairing.Equiv.comp g f).coweightEquiv ν = f.coweightEquiv (g.coweightEquiv ν) := rfl

theorem coweightEquiv_mul_apply {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing J ℤ M N} (x y : P.Aut) (ν : N) :
    (x * y).coweightEquiv ν = y.coweightEquiv (x.coweightEquiv ν) := rfl

theorem coweightEquiv_symm_apply' {J₁ J₂ M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂]
    {P₁ : RootPairing J₁ ℤ M₁ N₁} {P₂ : RootPairing J₂ ℤ M₂ N₂}
    (e : RootPairing.Equiv P₁ P₂) (ν : N₁) :
    (RootPairing.Equiv.symm P₁ P₂ e).coweightEquiv ν = e.coweightEquiv.symm ν := rfl

/-- Conjugation by `conjAut e⁻¹ x` on coweights. -/
theorem conj_mul_conj {H : Type*} [Group H] (r t q : H) :
    (r * t) * q * (r * t)⁻¹ = r * (t * q * t⁻¹) * r⁻¹ := by group

theorem coweightEquiv_conjAut_symm {J₁ J₂ M₁ N₁ M₂ N₂ : Type} [AddCommGroup M₁]
    [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂]
    {P₁ : RootPairing J₁ ℤ M₁ N₁} {P₂ : RootPairing J₂ ℤ M₂ N₂}
    (e : RootPairing.Equiv P₁ P₂) (x : P₂.Aut) (ν : N₁) :
    (StarActionIndependence.conjAut (RootPairing.Equiv.symm P₁ P₂ e) x).coweightEquiv ν =
      e.coweightEquiv (x.coweightEquiv (e.coweightEquiv.symm ν)) := by
  have h := congrArg (fun f => f.coweightEquiv ν)
    (StarActionIndependence.comp_eq_conjAut_comp (RootPairing.Equiv.symm P₁ P₂ e) x)
  simp only [coweightEquiv_comp_apply, coweightEquiv_symm_apply'] at h
  apply e.coweightEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, ← h]

theorem galois_lattice_identity {Y₀ Ya : Type*} [AddCommGroup Y₀] [AddCommGroup Ya]
    (c : Ya ≃ₗ[ℤ] Y₀) (s₀ w' : Y₀ → Y₀) (sa τ wa xa : Ya → Ya)
    (h1 : ∀ m, s₀ (c m) = c (sa m)) (h2 : ∀ m, sa m = τ (wa m)) (h3 : ∀ m, wa (xa m) = m)
    (h4 : ∀ ν, w' ν = c (xa (c.symm ν))) (ν : Y₀) :
    c.symm (s₀ (w' ν)) = τ (c.symm ν) := by
  rw [h4, h1, LinearEquiv.symm_apply_apply, h2, h3]

theorem embed_galois (a : Choice F G) (σ : Γ) :
    ∃ g : ComplexGL (theLGroup hG a₀).n, (g, σ) ∈ (theLGroup hG a₀).group ∧
      ∀ z, g * embed hG a₀ a z * g⁻¹ =
        embed hG a₀ a (z.comp (Elliptic.torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) := by
  set e := (transport hG a₀ a).equiv with he
  obtain ⟨wa, hwa⟩ := (pin hG a).exists_weyl_mul_galoisAction_eq_starAction σ
  set x : (pin hG a).toSplitPinning.rootDatum.Aut := wa.val⁻¹ with hx
  set w' := StarActionIndependence.conjAut (RootPairing.Equiv.symm _ _ e) x with hw'def
  have hw' : w' ∈ (baseDatum hG a₀).datum.weylGroup :=
    StarActionIndependence.conjAut_mem_weylGroup _ (inv_mem wa.2)
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := (exists_conj_iff_weyl (baseDatum hG a₀) (outerIncl hG a₀)
    w'.coweightEquiv).mpr ⟨w', hw', fun _ => rfl⟩
  refine ⟨rep (baseDatum hG a₀) (outerIncl hG a₀) h *
    blockShift (baseDatum hG a₀) (outerProj hG a₀ σ), ?_, fun z => ?_⟩
  · change rep (baseDatum hG a₀) (outerIncl hG a₀) h *
      blockShift (baseDatum hG a₀) (outerProj hG a₀ σ) *
        (blockShift (baseDatum hG a₀) (outerProj hG a₀ σ))⁻¹ ∈
          (rep (baseDatum hG a₀) (outerIncl hG a₀)).range
    rw [mul_inv_cancel_right]
    exact ⟨h, rfl⟩
  · have hS := blockShift_conj (baseDatum hG a₀) (outerIncl hG a₀) (outerProj hG a₀ σ)
      (dualSection (baseDatum hG a₀) (dualTransport hG a₀ a z))
    rw [dualPointAction_section] at hS
    rw [embed_apply, embed_apply, conj_mul_conj, hS, hh]
    refine congrArg (fun y => rep (baseDatum hG a₀) (outerIncl hG a₀)
      (dualSection (baseDatum hG a₀) y)) ?_
    refine MonoidHom.ext fun y => ?_
    induction y using Multiplicative.rec with
    | ofAdd ν =>
      change (dualAction (baseDatum hG a₀) ((outerIncl hG a₀) (outerProj hG a₀ σ)).val
          (dualTransport hG a₀ a z)) (Multiplicative.ofAdd (w'.coweightEquiv ν)) =
        z (Multiplicative.ofAdd (Elliptic.torusAction a σ⁻¹ (e.coweightEquiv.symm ν)))
      rw [dualAction_apply, dualTransport_apply]
      change z (Multiplicative.ofAdd (e.coweightEquiv.symm
          (((pin hG a₀).starAction σ).val.coweightEquiv (w'.coweightEquiv ν)))) =
        z (Multiplicative.ofAdd (((pin hG a).galoisAction σ).coweightEquiv
          (e.coweightEquiv.symm ν)))
      refine congrArg (fun m => z (Multiplicative.ofAdd m)) ?_
      refine galois_lattice_identity e.coweightEquiv
        (⇑((pin hG a₀).starAction σ).val.coweightEquiv) (⇑w'.coweightEquiv)
        (⇑((pin hG a).starAction σ).val.coweightEquiv)
        (⇑((pin hG a).galoisAction σ).coweightEquiv) (⇑wa.val.coweightEquiv)
        (⇑x.coweightEquiv) ?_ ?_ ?_ (fun ν => coweightEquiv_conjAut_symm e x ν) ν
      · intro m
        have := congrArg (fun f => f.coweightEquiv m) ((transport hG a₀ a).star σ)
        simpa only [coweightEquiv_comp_apply] using this
      · intro m
        rw [← hwa, coweightEquiv_mul_apply]
      · intro m
        rw [← coweightEquiv_mul_apply, hx, inv_mul_cancel]
        rfl

end Galois

end Langlands.Stabilization.Elliptic.DualModelConstruction
