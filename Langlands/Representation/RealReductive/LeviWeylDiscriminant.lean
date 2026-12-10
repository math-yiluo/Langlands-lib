import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.Regular

/-!
# The Lie algebra and the Weyl discriminant of `Z_G(A) = M A`

For a parabolic pair `P = MAN` of a linear real reductive group, this module compares the real
reductive groups `MA = P.leviGroup` (on `Z_G(A) = P.leviSubgroup`) and `M = P.zeroLevi`
(on `P.zeroLeviSubgroup`). The Lie algebra of `Z_G(A)` is `P.leviLie`, and it is the direct sum
`𝔪 ⊕ 𝔞` of the Lie algebra of `M` and the split part `𝔞`: for `X ∈ 𝔩`, `X - H(exp X)` lies in
`𝔪`, where `H = P.splitCoord`. The adjoint action of `z ∈ Z_G(A)` fixes `𝔞` and acts on `𝔪` as
the adjoint action of its `M`-component `P.zeroLeviPart z`, so its characteristic polynomial is
that of `Ad(P.zeroLeviPart z)` on `𝔪` times `(T - 1)^{dim 𝔞}`. Hence
`D_{MA}(z) = D_M(P.zeroLeviPart z)` for the Weyl discriminants, and `z` is regular in `MA` if and
only if its `M`-component is regular in `M`. Finally, the split Lie component of `M` is `0`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Langlands.LinearLieGroup

universe u v

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- `M ⊆ Z_G(A)`. -/
theorem zeroLeviSubgroup_le_leviSubgroup : P.zeroLeviSubgroup ≤ P.leviSubgroup :=
  fun _ hg => hg.1

/-! ## The Lie algebras of `Z_G(A)` and `M` -/

/-- The Lie algebra of `M` lies in that of `Z_G(A)`. -/
theorem mem_leviGroup_lieAlgebra_of_mem_zeroLevi {X : 𝔸} (hX : X ∈ P.zeroLevi.lieAlgebra) :
    X ∈ P.leviGroup.lieAlgebra := by
  rw [RealReductiveGroup.mem_lieAlgebra] at hX ⊢
  intro t
  obtain ⟨m, hm⟩ := hX t
  exact ⟨⟨m, P.zeroLeviSubgroup_le_leviSubgroup m.2⟩, hm⟩

/-- The Lie algebra of `M` lies in `𝔩 = Z_𝔤(𝔞)`. -/
theorem mem_leviLie_of_mem_zeroLevi {X : 𝔸} (hX : X ∈ P.zeroLevi.lieAlgebra) :
    X ∈ P.leviLie :=
  P.mem_leviGroup_lieAlgebra.mp (P.mem_leviGroup_lieAlgebra_of_mem_zeroLevi hX)

/-- **`𝔞` meets the Lie algebra of `M` in `0`.** -/
theorem eq_zero_of_mem_splitPart_of_mem_zeroLevi {X : 𝔸} (ha : X ∈ P.splitPart)
    (hm : X ∈ P.zeroLevi.lieAlgebra) : X = 0 := by
  obtain ⟨m, hm⟩ := P.zeroLevi.mem_lieAlgebra.mp hm 1
  rw [one_smul] at hm
  have hu : ((R.toUnits (P.splitPartExp ⟨X, ha⟩ : G) : 𝔸ˣ) : 𝔸) =
      ((R.toUnits (m : G) : 𝔸ˣ) : 𝔸) := by
    rw [splitPartExp, P.toUnits_leviExp, coe_expUnit]
    exact hm.symm
  have he : (P.splitPartExp ⟨X, ha⟩ : G) = m := R.toUnits_injective (Units.ext hu)
  have hmem : (P.splitPartExp ⟨X, ha⟩ : G) ∈ P.zeroLeviSubgroup := he ▸ m.2
  exact congrArg Subtype.val (P.eq_zero_of_splitPartExp_mem hmem)

/-- `H(exp (t X)) = t H(exp X)` for `X ∈ 𝔩`: the `𝔞`-coordinate is additive and continuous on
the one-parameter group `t ↦ exp (t X)`. -/
theorem splitCoord_leviExp_smul (t : ℝ) (X : P.leviLie) :
    P.splitCoord (P.leviExp (t • X)) = t • P.splitCoord (P.leviExp X) := by
  let f : ℝ →+ P.splitPart :=
    { toFun := fun s => P.splitCoord (P.leviExp (s • X))
      map_zero' := by
        simp only [zero_smul, P.leviExp_zero]
        exact P.splitCoord_of_mem P.zeroLeviSubgroup.one_mem
      map_add' := fun s s' => by
        rw [add_smul, P.leviExp_add_of_commute (by
          simp only [Submodule.coe_smul]
          exact ((Commute.refl (X : 𝔸)).smul_left s).smul_right s'), P.splitCoord_mul] }
  have hf : Continuous f :=
    P.continuous_splitCoord.comp (P.continuous_leviExp.comp (continuous_id.smul continuous_const))
  have h := map_real_smul f hf t 1
  simpa [f] using h

/-- **`𝔩 = 𝔪 + 𝔞`**: for `X ∈ 𝔩`, `X - H(exp X)` lies in the Lie algebra of `M`. Indeed
`exp (t (X - H)) = exp (t X) exp (-t H)` is the `M`-component of `exp (t X)`. -/
theorem sub_splitCoord_mem_zeroLevi (X : P.leviLie) :
    (X : 𝔸) - (P.splitCoord (P.leviExp X) : 𝔸) ∈ P.zeroLevi.lieAlgebra := by
  set H := P.splitCoord (P.leviExp X) with hHdef
  rw [RealReductiveGroup.mem_lieAlgebra]
  intro t
  refine ⟨P.zeroLeviPart (P.leviExp (t • X)), ?_⟩
  change ((R.toUnits (P.zeroLeviPart (P.leviExp (t • X)) : G) : 𝔸ˣ) : 𝔸) = _
  rw [coe_zeroLeviPart, P.splitCoord_leviExp_smul, ← hHdef, Subgroup.coe_mul, Subgroup.coe_inv,
    map_mul, map_inv, Units.val_mul, P.toUnits_leviExp, splitPartExp, P.toUnits_leviExp,
    coe_expUnit, coe_expUnit_inv]
  have hc : Commute ((t • X : P.leviLie) : 𝔸) (-((t • H : P.splitPart) : 𝔸)) := by
    simp only [Submodule.coe_smul]
    exact (((X.2.2 H H.2).smul_left t).smul_right t).neg_right
  calc _ = NormedSpace.exp (((t • X : P.leviLie) : 𝔸) + -((t • H : P.splitPart) : 𝔸)) :=
        (exp_add_of_commute' hc).symm
    _ = _ := by
        congr 1
        simp only [Submodule.coe_smul, sub_eq_add_neg, smul_add, smul_neg]

/-! ## The decomposition of the Lie algebra of `Z_G(A)` -/

/-- The Lie algebra `𝔪` of `M`, as a subspace of the Lie algebra of `Z_G(A)`. -/
def leviZeroLie : Submodule ℝ P.leviGroup.lieAlgebra where
  carrier := {X | (X : 𝔸) ∈ P.zeroLevi.lieAlgebra}
  add_mem' hX hY := P.zeroLevi.lieAlgebra.add_mem hX hY
  zero_mem' := P.zeroLevi.lieAlgebra.zero_mem
  smul_mem' c _ hX := P.zeroLevi.lieAlgebra.smul_mem c hX

/-- The split component `𝔞`, as a subspace of the Lie algebra of `Z_G(A)`. -/
def leviSplitLie : Submodule ℝ P.leviGroup.lieAlgebra where
  carrier := {X | (X : 𝔸) ∈ P.splitPart}
  add_mem' hX hY := P.splitPart.add_mem hX hY
  zero_mem' := P.splitPart.zero_mem
  smul_mem' c _ hX := P.splitPart.smul_mem c hX

/-- **The Lie algebra of `Z_G(A)` is `𝔪 ⊕ 𝔞`.** -/
theorem isCompl_leviZeroLie_leviSplitLie : IsCompl P.leviZeroLie P.leviSplitLie := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro X hm ha
    exact Subtype.ext (P.eq_zero_of_mem_splitPart_of_mem_zeroLevi ha hm)
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let X' : P.leviLie := ⟨X, P.mem_leviGroup_lieAlgebra.mp X.2⟩
    let H := P.splitCoord (P.leviExp X')
    have hH : (H : 𝔸) ∈ P.leviGroup.lieAlgebra :=
      P.mem_leviGroup_lieAlgebra.mpr (P.splitPart_le_leviLie H.2)
    exact Submodule.mem_sup.mpr
      ⟨X - ⟨H, hH⟩, P.sub_splitCoord_mem_zeroLevi X', ⟨H, hH⟩, H.2, sub_add_cancel X _⟩

/-- `Ad(z)` fixes `𝔞` for `z ∈ Z_G(A)`. -/
theorem leviGroup_adjoint_of_mem_leviSplitLie (z : P.leviSubgroup)
    {Y : P.leviGroup.lieAlgebra} (hY : Y ∈ P.leviSplitLie) : P.leviGroup.adjoint z Y = Y := by
  apply Subtype.ext
  rw [RealReductiveGroup.coe_adjoint_apply]
  have h := z.2 _ hY
  rw [R.ad_apply] at h
  exact h

/-- On `𝔪`, the adjoint action of `z ∈ Z_G(A)` is that of its `M`-component, since `exp 𝔞`
commutes with `𝔩`. -/
theorem coe_leviGroup_adjoint_of_mem_leviZeroLie (z : P.leviSubgroup)
    {Y : P.leviGroup.lieAlgebra} (hY : Y ∈ P.leviZeroLie) :
    ((P.leviGroup.adjoint z Y : P.leviGroup.lieAlgebra) : 𝔸) =
      ((P.zeroLevi.adjoint (P.zeroLeviPart z) ⟨Y, hY⟩ : P.zeroLevi.lieAlgebra) : 𝔸) := by
  rw [RealReductiveGroup.coe_adjoint_apply, RealReductiveGroup.coe_adjoint_apply]
  change ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) * Y * ((R.toUnits (z : G))⁻¹ : 𝔸ˣ) =
    ((R.toUnits (P.zeroLeviPart z : G) : 𝔸ˣ) : 𝔸) * Y *
      ((R.toUnits (P.zeroLeviPart z : G))⁻¹ : 𝔸ˣ)
  have hz := P.zeroLeviPart_mul_splitPartExp z
  have hca : Commute ((R.toUnits (P.splitPartExp (P.splitCoord z) : G) : 𝔸ˣ) : 𝔸) (Y : 𝔸) := by
    rw [splitPartExp, P.toUnits_leviExp, coe_expUnit]
    exact ((P.mem_leviGroup_lieAlgebra.mp Y.2).2 _ (P.splitCoord z).2).symm.exp_left
  rw [← hz, map_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]
  rw [← mul_assoc _ (Y : 𝔸), hca.eq, mul_assoc (Y : 𝔸), Units.mul_inv_cancel_left]

/-- `Ad(z)` preserves `𝔪` for `z ∈ Z_G(A)`. -/
theorem leviGroup_adjoint_mem_leviZeroLie (z : P.leviSubgroup)
    {Y : P.leviGroup.lieAlgebra} (hY : Y ∈ P.leviZeroLie) :
    P.leviGroup.adjoint z Y ∈ P.leviZeroLie := by
  change ((P.leviGroup.adjoint z Y : P.leviGroup.lieAlgebra) : 𝔸) ∈ P.zeroLevi.lieAlgebra
  rw [P.coe_leviGroup_adjoint_of_mem_leviZeroLie z hY]
  exact (P.zeroLevi.adjoint _ _).2

/-- The adjoint action of `z ∈ Z_G(A)` on `𝔪`. -/
def leviAdjointZero (z : P.leviSubgroup) : P.leviZeroLie →ₗ[ℝ] P.leviZeroLie :=
  (P.leviGroup.adjoint z).toLinearMap.restrict fun _ hY => P.leviGroup_adjoint_mem_leviZeroLie z hY

/-- `𝔪 ⊆ Lie(Z_G(A))` is the Lie algebra of the real reductive group `M`. -/
def leviZeroLieEquiv : P.leviZeroLie ≃ₗ[ℝ] P.zeroLevi.lieAlgebra where
  toFun X := ⟨X.1.1, X.2⟩
  invFun X := ⟨⟨X.1, P.mem_leviGroup_lieAlgebra_of_mem_zeroLevi X.2⟩, X.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The adjoint action of `z` on `𝔪` has the characteristic polynomial of the adjoint action of
its `M`-component for the real reductive group `M`. -/
theorem charpoly_leviAdjointZero (z : P.leviSubgroup) :
    (P.leviAdjointZero z).charpoly = (P.zeroLevi.adjoint (P.zeroLeviPart z)).toLinearMap.charpoly := by
  have h : P.leviZeroLieEquiv.conj (P.leviAdjointZero z) =
      (P.zeroLevi.adjoint (P.zeroLeviPart z)).toLinearMap := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    exact P.coe_leviGroup_adjoint_of_mem_leviZeroLie z _
  rw [← h, LinearEquiv.charpoly_conj]

/-- **`det(T - Ad z)` on the Lie algebra of `Z_G(A)` is `det(T - Ad m)` on that of `M`, times
`(T - 1)^{dim 𝔞}`**, where `m` is the `M`-component of `z`. -/
theorem charpoly_leviGroup_adjoint (z : P.leviSubgroup) :
    (P.leviGroup.adjoint z).toLinearMap.charpoly =
      (P.zeroLevi.adjoint (P.zeroLeviPart z)).toLinearMap.charpoly *
        (X - 1) ^ Module.finrank ℝ P.leviSplitLie := by
  let e := Submodule.prodEquivOfIsCompl _ _ P.isCompl_leviZeroLie_leviSplitLie
  have h : e.symm.conj (P.leviGroup.adjoint z).toLinearMap =
      (P.leviAdjointZero z).prodMap (1 : P.leviSplitLie →ₗ[ℝ] P.leviSplitLie) := by
    apply LinearMap.ext
    rintro ⟨Y, Z⟩
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply,
      Module.End.one_apply]
    change P.leviGroup.adjoint z ((Y : P.leviGroup.lieAlgebra) + (Z : P.leviGroup.lieAlgebra)) = _
    rw [map_add, P.leviGroup_adjoint_of_mem_leviSplitLie z Z.property]
    rfl
  rw [← P.charpoly_leviAdjointZero, ← LinearMap.charpoly_one, ← LinearMap.charpoly_prodMap, ← h,
    LinearEquiv.charpoly_conj]

/-! ## The Weyl discriminants of `Z_G(A)` and `M` -/

/-- The Weyl discriminant coefficients of `z ∈ Z_G(A)` are those of its `M`-component, shifted
by `dim 𝔞`. -/
theorem leviGroup_weylDiscriminantCoefficients (z : P.leviSubgroup) (j : ℕ) :
    P.leviGroup.weylDiscriminantCoefficients z j =
      if Module.finrank ℝ P.leviSplitLie ≤ j then
        P.zeroLevi.weylDiscriminantCoefficients (P.zeroLeviPart z)
          (j - Module.finrank ℝ P.leviSplitLie)
      else 0 := by
  unfold RealReductiveGroup.weylDiscriminantCoefficients
  rw [P.charpoly_leviGroup_adjoint, mul_comp, pow_comp, sub_comp, X_comp, one_comp, map_one,
    add_sub_cancel_right, coeff_mul_X_pow']

/-- The `M`-component of an element of `M` is the element itself. -/
theorem zeroLeviPart_of_mem (m : P.zeroLeviSubgroup) :
    P.zeroLeviPart ⟨m, P.zeroLeviSubgroup_le_leviSubgroup m.2⟩ = m := by
  apply Subtype.ext
  rw [coe_zeroLeviPart, P.splitCoord_of_mem (m := ⟨m, _⟩) m.property, P.splitPartExp_zero,
    inv_one, mul_one]

private theorem nat_find_eq_add {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∃ n, p n) (hq : ∃ n, q n) (d : ℕ) (h1 : ∀ j, p (j + d) ↔ q j)
    (h2 : ∀ j < d, ¬ p j) : Nat.find hp = Nat.find hq + d := by
  rw [Nat.find_eq_iff]
  refine ⟨(h1 _).mpr (Nat.find_spec hq), fun n hn hpn => ?_⟩
  by_cases hnd : n < d
  · exact h2 n hnd hpn
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + d := ⟨n - d, by omega⟩
    exact Nat.find_min hq (by omega : k < Nat.find hq) ((h1 k).mp hpn)

private theorem exists_coeff_iff (j : ℕ) :
    (∃ g ∈ connectedComponent (1 : P.leviSubgroup),
        P.leviGroup.weylDiscriminantCoefficients g (j + Module.finrank ℝ P.leviSplitLie) ≠ 0) ↔
      ∃ m ∈ connectedComponent (1 : P.zeroLeviSubgroup),
        P.zeroLevi.weylDiscriminantCoefficients m j ≠ 0 := by
  constructor
  · rintro ⟨g, hg, hne⟩
    refine ⟨P.zeroLeviPart g, ?_, ?_⟩
    · have h := P.continuous_zeroLeviPart.image_connectedComponent_subset (1 : P.leviSubgroup)
      rw [map_one] at h
      exact h ⟨g, hg, rfl⟩
    · rw [P.leviGroup_weylDiscriminantCoefficients, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel] at hne
      exact hne
  · rintro ⟨m, hm, hne⟩
    let ι : P.zeroLeviSubgroup → P.leviSubgroup :=
      fun m => ⟨m, P.zeroLeviSubgroup_le_leviSubgroup m.2⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    refine ⟨ι m, ?_, ?_⟩
    · have h := hι.image_connectedComponent_subset (1 : P.zeroLeviSubgroup)
      exact h ⟨m, hm, rfl⟩
    · rw [P.leviGroup_weylDiscriminantCoefficients, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel, P.zeroLeviPart_of_mem]
      exact hne

private theorem not_exists_coeff_lt (j : ℕ) (hj : j < Module.finrank ℝ P.leviSplitLie) :
    ¬ ∃ g ∈ connectedComponent (1 : P.leviSubgroup),
      P.leviGroup.weylDiscriminantCoefficients g j ≠ 0 := by
  rintro ⟨g, -, hne⟩
  rw [P.leviGroup_weylDiscriminantCoefficients, ite_eq_right (Nat.not_le.mpr hj)] at hne
  exact hne rfl

/-- **`D_{MA}(z) = D_M(m)`**: the Weyl discriminant of `z ∈ Z_G(A) = M A` for the real reductive
group `Z_G(A)` is the Weyl discriminant of its `M`-component for the real reductive group `M`. -/
theorem leviGroup_weylDiscriminant (z : P.leviSubgroup) :
    P.leviGroup.weylDiscriminant z = P.zeroLevi.weylDiscriminant (P.zeroLeviPart z) := by
  classical
  unfold RealReductiveGroup.weylDiscriminant
  rw [nat_find_eq_add _ _ (Module.finrank ℝ P.leviSplitLie) (P.exists_coeff_iff)
    (P.not_exists_coeff_lt), P.leviGroup_weylDiscriminantCoefficients,
    ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- `z ∈ Z_G(A)` is regular for `Z_G(A)` if and only if its `M`-component is regular for `M`. -/
theorem leviGroup_isRegular_iff (z : P.leviSubgroup) :
    P.leviGroup.IsRegular z ↔ P.zeroLevi.IsRegular (P.zeroLeviPart z) := by
  unfold RealReductiveGroup.IsRegular
  rw [P.leviGroup_weylDiscriminant]

/-! ## The split component of `M` -/

/-- **The split Lie component of `M` is `0`.** A `†`-fixed element `X` of the centre of the Lie
algebra of `M` commutes with `𝔞` and with `𝔪`, hence with `𝔩 = 𝔪 + 𝔞`, so it lies in `𝔞`
(`ParabolicPair.mem_splitPart`), and `𝔞` meets the Lie algebra of `M` in `0`. -/
theorem zeroLevi_lieSplitComponent_eq_bot : P.zeroLevi.lieSplitComponent = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  obtain ⟨hdag, hcomm⟩ := P.zeroLevi.mem_lieSplitComponent_iff_commute.mp hX
  have hXl := P.mem_leviLie_of_mem_zeroLevi X.2
  have ha : (X : 𝔸) ∈ P.splitPart := by
    refine P.mem_splitPart X hXl.1 hdag fun Y hY hYc => ?_
    let Y' : P.leviLie := ⟨Y, hY, fun H hH => (hYc H hH).symm⟩
    let H := P.splitCoord (P.leviExp Y')
    have h1 : Commute (X : 𝔸) (Y - H) := hcomm ⟨Y - H, P.sub_splitCoord_mem_zeroLevi Y'⟩
    have h2 : Commute (X : 𝔸) (H : 𝔸) := hXl.2 H H.2
    simpa using (h1.add_right h2).eq
  exact Subtype.ext (P.eq_zero_of_mem_splitPart_of_mem_zeroLevi ha X.2)

end ParabolicPair

end Langlands.RealReductive
