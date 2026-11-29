import Langlands.AlgebraicGeometry.CartierBoundaryResidueDimension

/-! # Strict residue transcendence degree drop away from the generic point -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Algebra TopologicalSpace

namespace Langlands.AlgebraicGeometry

open SchemeFiberGeometry

/-- A nongeneric point of an integral scheme locally of finite type over a
field has strictly smaller residue transcendence degree than the generic point. -/
def ResidueFieldTrdegStrictDropStatement : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] {x : X},
    x ≠ genericPoint X →
      Scheme.residueFieldTrdeg p x < Scheme.residueFieldTrdeg p (genericPoint X)

set_option backward.isDefEq.respectTransparency false in
theorem residueFieldTrdeg_lt_of_ne_genericPoint : ResidueFieldTrdegStrictDropStatement.{u} := by
  intro k _ X _ p _ x hx
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let U : X.affineOpens := ⟨V, hV⟩
  let R := Γ(X, U.1)
  let v := U.2.primeIdealOf ⟨x, hxV⟩
  have hv : U.2.fromSpec v = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have : Nonempty U.1 := ⟨⟨x, hxV⟩⟩
  have : IsDomain R := inferInstance
  let : Algebra k R := fieldAffineSectionsAlgebra p U
  have : Algebra.FiniteType k R := fieldAffineSections_finiteType U
  have hne : v ≠ (⊥ : PrimeSpectrum R) := by
    intro h
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    apply hx
    rw [← hv, h, ← genericPoint_eq_bot_of_affine]
    exact genericPoint_eq_of_isOpenImmersion U.2.fromSpec
  have hheight : 1 ≤ Order.height v :=
    Order.one_le_iff_ne_zero.mpr (Order.height_pos_of_bot_lt (bot_lt_iff_ne_bot.mpr hne)).ne'
  let n := finiteTypeDomainDimension k R
  let d := finiteTypeDomainDimension k (R ⧸ v.asIdeal)
  have hc : Order.coheight v = d := WithBot.coe_inj.mp
    ((ringKrullDim_quotient_eq_coheight v).symm.trans
      (ringKrullDim_eq_finiteTypeDomainDimension k _))
  have hdim : ((Order.height v + Order.coheight v : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R := by
    change _ ≤ Order.krullDim (PrimeSpectrum R)
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun w : PrimeSpectrum R ↦
      Order.height w + Order.coheight w) v)
  rw [hc, ringKrullDim_eq_finiteTypeDomainDimension k R] at hdim
  have hbound : (1 : ℕ∞) + (d : ℕ∞) ≤ n :=
    (add_le_add hheight (le_refl (d : ℕ∞))).trans (WithBot.coe_le_coe.mp hdim)
  have hnd : 1 + d ≤ n := by exact_mod_cast hbound
  have hn : (n : Cardinal) = trdeg k R :=
    Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType
  have hd : (d : Cardinal) = trdeg k (R ⧸ v.asIdeal) :=
    Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType
  rw [genericResidueTrdeg_affineChart U, ← hv, residueFieldTrdeg_affineChart U v, ← hn, ← hd]
  exact_mod_cast (show d < n by omega)

end Langlands.AlgebraicGeometry
