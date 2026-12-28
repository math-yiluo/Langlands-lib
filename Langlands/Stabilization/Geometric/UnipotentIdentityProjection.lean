import Langlands.Stabilization.Geometric.UnipotentTensorTests

/-! # Projecting extended unipotent indices to the original identity part -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.CoefficientCase.Enlargement

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement S}

/-- A single ordinary product in the same part fixes the original part of
an extended product, even if that product is not itself orbital. -/
theorem OrdinaryProducts.original_part (ho : Y.OrdinaryProducts)
    (δ : A.D.ΔE) (l : Y.I.Stable) (x : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (he : (Y.I.product x k).1 = (Y.I.productE δ l).1) : x.1 = δ.1 := by
  obtain ⟨i,t,ht⟩ : ∃ (i : A.D.gamma δ.1) (t : A.Z.unramifiedClasses A.V S),
      Y.I.product ⟨δ.1,i⟩ t = Y.I.product x k := by
    generalize Y.I.product x k = z at he ⊢
    obtain ⟨q,j⟩ := z
    change q = _ at he
    subst q
    exact ho δ l j
  exact congrArg Sigma.fst (Prod.mk.inj (Y.I.product_injective
    (a₁ := (x,k)) (a₂ := (⟨δ.1,i⟩,t)) ht.symm)).1

open scoped CategoryTheory.MonObj in
theorem OrdinaryProducts.original_identity (ho : Y.OrdinaryProducts)
    (δ : A.D.ΔE) (l : Y.I.Stable) (h : A.ζ.IsUnipotentPart S (Y.I.productE δ l).1) :
    A.ζ.IsUnipotentPart A.V δ.1 := by
  obtain ⟨i⟩ := A.G.nonempty
  have hx : (A.G.component i).Unipotent 1 := by
    intro n ρ
    rw [map_one,Matrix.GeneralLinearGroup.coe_one,sub_self]
    exact ⟨1,pow_one _⟩
  let a := Descent.RationalOrbit.pure (H := A.G) (i := i) A.ζ unipotentBounded Y.T.arch hx
  have hu := a.mem_Γunip_of_one Y.D rfl
  obtain ⟨c,k,he,hc,_⟩ := (unipotentFactorization.{0,0,0,0,0} Y).1 a hu
  have hp : Y.I.product (A.D.orbital c) k = Y.D.orbital (Y.P.productClass c k) :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital c k))
  have hq : A.ζ.IsUnipotentPart S (Y.I.product (A.D.orbital c) k).1 := by
    rw [hp,← he]
    exact (Y.D.mem_Γunip_iff_part _).mp hu
  rw [← ho.original_part δ l _ _ (hq.unique h)]
  exact (A.D.mem_Γunip_iff_part _).mp hc

namespace Coverage

variable (h : Y.Coverage)

include h in
theorem decompose (d : Y.D.ΔE) (hd : A.ζ.IsUnipotentPart S d.1) :
    ∃ (δ : A.D.ΔE) (l : Y.I.Stable), Y.I.productE δ l = d ∧ A.ζ.IsUnipotentPart A.V δ.1 := by
  obtain ⟨ix,k,hk⟩ := Y.ordinary_at_identity
  obtain ⟨⟨δ,l⟩,he⟩ := h.products.factors_of_part h.independent h.spans ix k d (hd.unique hk)
  refine ⟨δ,l,he,h.products.original_identity δ l ?_⟩
  rwa [show Y.I.productE δ l = d from he]

/-- Keep both indices while restricting the original coordinate to the
identity. No ellipticity or visibility restriction occurs here. -/
def projectIdentity (h : Y.Coverage) : {d : Y.D.ΔE // A.ζ.IsUnipotentPart S d.1} ↪
    {δ : A.D.ΔE // A.ζ.IsUnipotentPart A.V δ.1} × Y.I.Stable := by
  let X := {d : Y.D.ΔE // A.ζ.IsUnipotentPart S d.1}
  choose δ l ht using fun d : X => h.decompose d.val d.property
  refine ⟨fun d => (⟨δ d,(ht d).2⟩,l d),fun a b he => Subtype.ext ?_⟩
  have he₁ : δ a = δ b := congrArg Subtype.val (Prod.mk.inj he).1
  have he₂ : l a = l b := (Prod.mk.inj he).2
  rw [← (ht a).1,← (ht b).1,he₁,he₂]

theorem projectIdentity_spec (d : {d : Y.D.ΔE // A.ζ.IsUnipotentPart S d.1}) :
    Y.I.productE (h.projectIdentity d).1.val (h.projectIdentity d).2 = d.val :=
  (h.decompose d.val d.property).choose_spec.choose_spec.1

end Coverage

theorem OrdinaryProducts.index_identity (ho : Y.OrdinaryProducts) {q : A.ζ.Part S}
    (hq : A.ζ.IsUnipotentPart S q) (a : Y.SourceIndex q) :
    A.ζ.IsUnipotentPart A.V (Y.indexFactors a).1.1 := by
  apply ho.original_identity _ (Y.indexFactors a).2
  cases a with
  | inl x =>
    rw [show Y.I.productE (Y.indexFactors (.inl x)).1 (Y.indexFactors (.inl x)).2 =
      ⟨q,x.val.val.2⟩ from x.property.2.2.choose_spec]
    exact hq
  | inr j =>
    rw [show Y.I.productE (Y.indexFactors (.inr j)).1 (Y.indexFactors (.inr j)).2 =
      ⟨q,j.val⟩ from j.property.2.2.2.choose_spec]
    exact hq

end Langlands.Stabilization.Geometric.CoefficientCase.Enlargement
