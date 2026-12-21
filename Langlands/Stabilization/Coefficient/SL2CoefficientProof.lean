import Langlands.Stabilization.Coefficient.SL2Coefficient
import Langlands.Stabilization.Coefficient.SL2CentresProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof

/-! # The global coefficients of the quadratic torus of `SL₂` -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Data.SL2EllipticTorus Endoscopy.Parameter

namespace SL2CoefficientProof

/-! ### Component orders -/

/-- A trivial topological group has one component. -/
private theorem componentOrder_eq_one (A : Type*) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Subsingleton A] : componentOrder A = 1 := by
  unfold componentOrder
  rw [Subgroup.index_eq_one]
  exact eq_top_iff.2 fun x _ => by
    rw [Subsingleton.elim x 1]
    exact Subgroup.one_mem _

private theorem componentOrder_eq_card (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [Finite G] : componentOrder G = Nat.card G := by
  have h : Subgroup.connectedComponentOfOne G = ⊥ :=
    SetLike.ext' (connectedComponent_eq_singleton (1 : G))
  rw [componentOrder, h, Subgroup.index_bot]

theorem subsingleton_of_le_bot {G : Type*} [Group G] {U : Subgroup G} (h : U ≤ ⊥) :
    Subsingleton U :=
  ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 (h a.2)).trans (Subgroup.mem_bot.1 (h b.2)).symm)⟩

theorem neutral_le {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) : neutral U ≤ U :=
  Subgroup.map_subtype_le _

/-- The fixed ambient centre lies in the centre of the dual group. -/
theorem fixedG_le_center {W : Type*} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W) :
    fixedG L ≤ center L.toMatrixLGroup := by
  rintro g ⟨hg, hc⟩
  refine ⟨hg, Subgroup.mem_centralizer_iff.2 fun x hx => ?_⟩
  have hc' := Subgroup.mem_comap.1 hc
  have hx' := Subgroup.mem_comap.1 hx
  have := congrArg Prod.fst (Subgroup.mem_centralizer_iff.1 hc' (MonoidHom.inl _ W x) hx')
  simpa using this

/-! ### Character modules -/

section Lattice

variable {Γ M : Type*} [Group Γ] [AddCommGroup M]

/-- The determinant of `MW` on the zero lattice. -/
theorem quotientDet_of_subsingleton [Subsingleton M] (θ : M ≃ₗ[ℤ] M) :
    quotientDet ℚ θ = 1 := by
  unfold quotientDet
  simp only
  rw [LinearMap.det_eq_one_of_subsingleton, abs_one]

theorem subsingleton_coinvariants [Subsingleton M] (ρ : Representation ℤ Γ M) :
    Subsingleton (Representation.Coinvariants ρ) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective ρ a
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective ρ b
  rw [Subsingleton.elim x y]

theorem isCyclic_of_subsingleton_module [Subsingleton M] (ρ : Representation ℤ Γ M) :
    IsCyclic (Γ ⧸ ρ.ker) := by
  have : Subsingleton (Γ ⧸ ρ.ker) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (MonoidHom.mem_ker.2 (LinearMap.ext fun _ => Subsingleton.elim _ _))⟩
  infer_instance

end Lattice

/-! ### Automorphisms modulo the dual torus -/

section Automorphisms

private theorem weyl_normalizes_torus (g : ComplexGL 3) :
    g ∈ torusGroup ↔ weyl * g * weyl⁻¹ ∈ torusGroup := by
  have f : ∀ x ∈ torusGroup, weyl * x * weyl⁻¹ ∈ torusGroup := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t⁻¹, (weyl_conj_torus t).symm⟩
  refine ⟨f g, fun h => ?_⟩
  have hh := f _ h
  rwa [← mul_assoc, ← mul_assoc, weyl_mul_self, one_mul, mul_assoc, weyl_inv,
    weyl_mul_self, mul_one] at hh

variable {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (WE : Subgroup W) (hWE : WE.index = 2) (hopen : IsOpen (WE : Set W))

private theorem weyl_mem_aut : weyl ∈ (datum WE hWE hopen).aut := by
  refine ⟨(mem_lgroup_dual (W := W) weyl).2 weyl_mem, ?_, 1, (center (lgroup W)).one_mem, ?_⟩
  · apply Subgroup.conjAct_pointwise_smul_eq_self
    change (weyl, (1 : W)) ∈ Subgroup.normalizer (endoscopicGroup WE hWE : Set (ComplexGL 3 × W))
    rw [Subgroup.mem_normalizer_iff]
    rintro ⟨g, w⟩
    change g * (weylHom WE hWE w)⁻¹ ∈ torusGroup ↔
      weyl * g * weyl⁻¹ * (weylHom WE hWE (1 * w * 1⁻¹))⁻¹ ∈ torusGroup
    have hc : weyl⁻¹ * (weylHom WE hWE w)⁻¹ = (weylHom WE hWE w)⁻¹ * weyl⁻¹ := by
      rw [weylHom_apply]
      split_ifs <;> simp
    rw [one_mul, inv_one, mul_one, mul_assoc (weyl * g), hc, ← mul_assoc, mul_assoc weyl g]
    exact weyl_normalizes_torus _
  · change weyl * sElt * weyl⁻¹ = 1 * sElt
    rw [← sElt_mul_weyl, mul_inv_cancel_right, one_mul]

/-- The two classes are represented by the identity and the Weyl element. -/
theorem card_autModDual (hz : center (lgroup W) = ⊥) :
    Nat.card (datum WE hWE hopen).AutModDual = 2 := by
  change (datum WE hWE hopen).dual.relIndex (datum WE hWE hopen).aut = 2
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨weyl, weyl_mem_aut WE hWE hopen, ?_, ?_⟩
  · intro hw
    obtain ⟨t, ht⟩ := (SL2Centres.mem_datum_dual WE hWE hopen).1 hw
    have he := congrArg (fun x : ComplexGL 3 => x.val 1 1) ht
    norm_num [torus_val, torusMatrix, weyl, weylMatrix] at he
  · rintro g ⟨hg, -, z, hz', hs⟩
    change ComplexGL 3 at g z
    have h1 : z = 1 := by
      change z ∈ center (lgroup W) at hz'
      rw [hz] at hz'
      exact hz'
    change g * sElt * g⁻¹ = z * sElt at hs
    rw [h1, one_mul, mul_inv_eq_iff_eq_mul] at hs
    rcases centralizer_sElt ((mem_lgroup_dual (W := W) g).1 hg) hs.symm with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inr ((SL2Centres.mem_datum_dual WE hWE hopen).2 ⟨t, ht.symm⟩)
    · left
      apply (SL2Centres.mem_datum_dual WE hWE hopen).2
      refine ⟨t, ?_⟩
      change torus t = g * weyl
      rw [ht, mul_assoc, weyl_mul_self, mul_one]

omit [IsTopologicalGroup W] in
private theorem aut_component_order {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    (D : EndoscopicDatum L a) (hd : IsClosed (D.dual : Set (ComplexGL L.n)))
    (hc : Nat.card D.AutModDual = 2) : autComponentOrder D = 2 := by
  have : Finite D.AutModDual := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have : IsClosed (D.dual.subgroupOf D.aut : Set D.aut) := hd.preimage continuous_subtype_val
  exact (componentOrder_eq_card D.AutModDual).trans hc

/-- Both orders come from the torus and its translate by the Weyl element. -/
theorem slTwoAutomorphismOrders (hz : center (lgroup W) = ⊥)
    (hk : (datum WE hWE hopen).outKernel = (datum WE hWE hopen).dual) :
    Nat.card (datum WE hWE hopen).Out = 2 ∧ autComponentOrder (datum WE hWE hopen) = 2 := by
  let D := datum WE hWE hopen
  have hc := card_autModDual WE hWE hopen hz
  refine ⟨(D.card_out_eq_of_outKernel_eq hk).trans hc, ?_⟩
  refine aut_component_order D ?_ hc
  change IsClosed {g : ComplexGL 3 | g * (weylHom WE hWE 1)⁻¹ ∈ torusGroup}
  simp only [map_one, inv_one, mul_one]
  exact isClosed_torusGroup

end Automorphisms

section Datum

variable {F : Type} [Field F] [NumberField F] (E : IntermediateField F (AlgebraicClosure F))

theorem index_fixingSubgroup (h : Module.finrank F E = 2) : E.fixingSubgroup.index = 2 := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  rw [← E.finrank_eq_fixingSubgroup_index, h]

theorem isCyclic_of_ker (h : Module.finrank F E = 2) {M : Type*} [AddCommGroup M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M) (hker : ρ.ker = E.fixingSubgroup) :
    IsCyclic (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) := by
  have hc : Nat.card (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) = 2 := by
    change ρ.ker.index = 2
    rw [hker]
    exact index_fixingSubgroup E h
  exact isCyclic_of_prime_card hc

theorem kerOne_card_eq_one {M : Type} [AddCommGroup M]
    [Module.Finite ℤ M] (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (hc : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ ρ.ker)) : Nat.card (kerOne ρ hρ) = 1 := by
  have := (kerOneFacts ρ hρ).2 hc
  exact Nat.card_of_subsingleton (0 : kerOne ρ hρ)

end Datum

end SL2CoefficientProof

open SL2CoefficientProof in
/-- For every quadratic extension and every realization in the specified coordinates,
all four global coefficients give the factor in Labesse–Langlands §5. -/
theorem sl2Coefficient : SL2CoefficientStatement := by
  intro F _ _ E h D
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hex, hcen, hfix, hout⟩ := sl2Centres E h
  refine ⟨hex, fun A hA => ?_⟩
  obtain ⟨-, hGsub, hHker, -⟩ := hA
  have := hGsub
  -- the ambient centres
  have hcen' : center ((lgroup Gal(AlgebraicClosure F/F)).untwisted).toMatrixLGroup = ⊥ := hcen
  have hfixG : fixedG (lgroup Gal(AlgebraicClosure F/F)).untwisted = ⊥ :=
    le_bot_iff.1 (hcen' ▸ fixedG_le_center _)
  -- localization kernels
  have hGk : A.G.kernelOrder = 1 :=
    kerOne_card_eq_one A.G.ρ A.G.smooth (isCyclic_of_subsingleton_module A.G.ρ)
  have hHk : A.H.kernelOrder = 1 :=
    kerOne_card_eq_one A.H.ρ A.H.smooth (isCyclic_of_ker E h A.H.ρ hHker)
  have hk : k A = 1 := by
    simp only [k, hGk, hHk]
    norm_num
  -- the determinant
  have hj : j A = 1 := by
    have := subsingleton_coinvariants A.G.ρ
    exact quotientDet_of_subsingleton A.θ
  -- fixed endoscopic centre
  have hsne : sElt ≠ 1 := by
    intro hs
    have := congrArg (fun g : ComplexGL 3 => g.val 0 0) hs
    simp [sElt, torus_val, torusMatrix] at this
    norm_num at this
  have hcardH : Nat.card (fixedH D) = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨1, (hfix 1).2 (Or.inl rfl)⟩, ⟨sElt, (hfix sElt).2 (Or.inr rfl)⟩, ?_, ?_⟩
    · intro hc
      exact hsne (congrArg Subtype.val hc).symm
    · ext ⟨z, hz⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases (hfix z).1 hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hbar : barredCentreOrder D = 2 := by
    unfold barredCentreOrder
    rw [hfixG, Subgroup.relIndex_bot_left, hcardH]
  have hcompH : componentOrder (fixedH D) = 2 := by
    have : Finite (fixedH D) := Nat.finite_of_card_ne_zero (by rw [hcardH]; norm_num)
    rw [componentOrder_eq_card, hcardH]
  have hcompG : componentOrder (fixedG (lgroup Gal(AlgebraicClosure F/F)).untwisted) = 1 := by
    have := subsingleton_of_le_bot hfixG.le
    exact componentOrder_eq_one _
  have hov : componentOrder (overlap D) = 1 := by
    have : Subsingleton (overlap D) :=
      subsingleton_of_le_bot ((inf_le_left.trans (neutral_le _)).trans hfixG.le)
    exact componentOrder_eq_one _
  have hdelta : delta D = 1 / 2 := by
    unfold delta
    rw [hcompG, hcompH, hov]
    norm_num
  have hkappa : componentOrder (kappaG (lgroup Gal(AlgebraicClosure F/F)).untwisted) = 1 := by
    have : Subsingleton (kappaG (lgroup Gal(AlgebraicClosure F/F)).untwisted) :=
      subsingleton_of_le_bot ((inf_le_left.trans (neutral_le _)).trans hfixG.le)
    exact componentOrder_eq_one _
  have hcq : componentOrder (centralQuotient D) = 1 := by
    have : Subsingleton (centralLifts D) := subsingleton_of_le_bot (inf_le_left.trans hcen'.le)
    have : Subsingleton (centralQuotient D) := ⟨fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      rw [Subsingleton.elim a b]⟩
    exact componentOrder_eq_one _
  -- `Out` and automorphisms modulo the dual group
  obtain ⟨hOut, haut⟩ : Nat.card D.Out = 2 ∧ autComponentOrder D = 2 :=
    slTwoAutomorphismOrders E.fixingSubgroup (index_fixingSubgroup E h)
      E.fixingSubgroup_isOpen hcen hout
  -- Relative Tamagawa factors via the matrix fixed centres.
  obtain ⟨-, -, -, hCG, hCH, -⟩ := fixedCoordinates A
  have htauG : A.G.tau = 1 := by
    unfold CentreModel.tau tauOne
    rw [← hCG, hcompG, show Nat.card (kerOne A.G.ρ A.G.smooth) = 1 from hGk]
    norm_num
  have htauH : A.H.tau = 2 := by
    unfold CentreModel.tau tauOne
    rw [← hCH, hcompH, show Nat.card (kerOne A.H.ρ A.H.smooth) = 1 from hHk]
    norm_num
  refine ⟨hGk, hHk, hj, hbar, hOut, haut, hdelta, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mwCoefficient
    unfold autComponentOrder at haut
    rw [hj, haut, hk, hdelta]
    norm_num
  · unfold arthurCoefficient
    rw [hkappa, hk, hbar, hOut]
    norm_num
  · unfold ksCoefficient ksAmbient
    rw [htauG, hcq, hov, hOut, htauH]
    norm_num
  · unfold kottwitzCoefficient
    rw [htauG, htauH, hOut]
    norm_num
  · unfold kottwitzCoefficient labesseLanglandsFactor
    rw [htauG, htauH, hOut]
    norm_num

end Langlands.Stabilization.Coefficient
