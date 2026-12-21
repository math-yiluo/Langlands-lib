import Langlands.Stabilization.Coefficient.EvenGLCentres
import Langlands.Stabilization.Coefficient.EvenGLDatumProof

/-! # Character models for the two centres of the pinned even twist -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Shimura.KottwitzDual Matrix Multiplicative
  Representation Topology

variable {n : ℕ} {θ : ComplexGL n ≃* ComplexGL n}

private theorem first_entry (i : Fin n) (z : ℂˣ) :
    let j := finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin n)
    (Doubling.graph θ (GeneralLinearGroup.scalar (Fin n) z)).val j j = z.val := by
  intro j
  change fromBlocks (Matrix.scalar (Fin n) z.val) 0 0
    (θ (GeneralLinearGroup.scalar (Fin n) z)).val
    (finSumFinEquiv.symm j) (finSumFinEquiv.symm j) = _
  simp [j]

private theorem continuous_scalar_matrix (n : ℕ) :
    Continuous (GeneralLinearGroup.scalar (Fin n) : ℂˣ → ComplexGL n) := by
  have h : Continuous (fun z : ℂˣ => Matrix.scalar (Fin n) z.val) := by
    refine continuous_matrix fun i j => ?_
    by_cases hij : i = j
    · simpa [hij] using (Units.continuous_val : Continuous (Units.val : ℂˣ → ℂ))
    · simp [hij, continuous_const]
  rw [Units.continuous_iff]
  exact ⟨h, h.comp continuous_inv⟩

/-- If the graph of evaluation at a cyclic generator has image `Z`, its inverse
identifies `Z` with the character group and induces the matrix topology. -/
private theorem cyclic_coordinates (hn : 0 < n) (hc : Continuous θ)
    (Z : Subgroup (ComplexGL (n + n))) {M : Type} [AddCommGroup M]
    (a : M) (ha : ∀ m, ∃ k : ℤ, k • a = m)
    (hZ : ∀ g, g ∈ Z ↔ ∃ χ : Multiplicative M →* ℂˣ,
      Doubling.graph θ (GeneralLinearGroup.scalar (Fin n) (χ (ofAdd a))) = g) :
    ∃ E : Z ≃* (Multiplicative M →* ℂˣ),
      (∀ z : Z, Doubling.graph θ (GeneralLinearGroup.scalar (Fin n) (E z (ofAdd a))) = z.val) ∧
      IsInducing (fun z : Z => fun m : M => E z (ofAdd m)) := by
  let i : Fin n := ⟨0, hn⟩
  let j := finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin n)
  let d := (Doubling.graph θ).comp (GeneralLinearGroup.scalar (Fin n))
  let f : (Multiplicative M →* ℂˣ) →* Z :=
    (d.comp (MonoidHom.eval (ofAdd a))).codRestrict Z (fun χ => (hZ _).mpr ⟨χ, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro χ ψ he
      have hv : χ (ofAdd a) = ψ (ofAdd a) := by
        apply Units.ext
        rw [← first_entry (θ := θ) i, ← first_entry (θ := θ) i (ψ (ofAdd a))]
        exact congrArg (fun z : Z => z.val.val j j) he
      apply MonoidHom.ext
      intro x
      obtain ⟨k, hk⟩ := ha x.toAdd
      change χ (ofAdd x.toAdd) = ψ (ofAdd x.toAdd)
      rw [← hk, ofAdd_zsmul, map_zpow, map_zpow, hv]
    · intro z
      obtain ⟨χ, hχ⟩ := (hZ _).mp z.property
      exact ⟨χ, Subtype.ext hχ⟩
  let E := (MulEquiv.ofBijective f hf).symm
  have he (z : Z) : d (E z (ofAdd a)) = z.val :=
    congrArg Subtype.val (E.symm_apply_apply z)
  refine ⟨E, he, ?_⟩
  have hgen : Continuous (fun z : Z => E z (ofAdd a)) := by
    apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
    have hentry (z : Z) : (E z (ofAdd a)).val = z.val.val j j := by
      rw [← first_entry (θ := θ) i]
      exact congrArg (fun g : ComplexGL (n + n) => g.val j j) (he z)
    simp only [Function.comp_def, hentry]
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem j j
  have hev : Continuous (fun z : Z => fun m : M => E z (ofAdd m)) := by
    apply continuous_pi
    intro m
    obtain ⟨k, rfl⟩ := ha m
    simp only [ofAdd_zsmul, map_zpow]
    exact hgen.zpow k
  have hd : Continuous d := (Doubling.continuous_graph hc).comp (continuous_scalar_matrix n)
  apply IsInducing.of_comp hev (hd.comp (continuous_apply a : Continuous (fun t : M → ℂˣ => t a)))
  simp only [Function.comp_def, he]
  exact IsInducing.subtypeVal

private theorem twist_scalar_matrix (z : ℂˣ) :
    twist n ℂ (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) z⁻¹ := by
  have ht : transposeInv n ℂ (GeneralLinearGroup.scalar (Fin n) z) =
      GeneralLinearGroup.scalar (Fin n) z⁻¹ := by
    apply Units.ext
    rw [transposeInv_val, ← map_inv, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, diagonal_transpose]
  rw [twist_apply, ht, ← GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

private theorem scalar_neg_one (n : ℕ) :
    GeneralLinearGroup.scalar (Fin n) (-1 : ℂˣ) = -1 := by
  apply Units.ext
  rw [GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one, map_neg, map_one,
    Units.val_neg, Units.val_one]

private theorem sign_values (z : ℂˣ) :
    (∃ χ : Multiplicative (ZMod 2) →* ℂˣ, χ (ofAdd 1) = z) ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨χ, rfl⟩
    have hs : χ (ofAdd 1) * χ (ofAdd 1) = 1 := by
      rw [← map_mul, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero, map_one]
    have hv : (χ (ofAdd 1)).val * (χ (ofAdd 1)).val = 1 := congrArg Units.val hs
    rcases mul_self_eq_one_iff.mp hv with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    let s : ZMod 2 → ℂˣ := fun x => if x = 0 then 1 else -1
    have hs (x y : ZMod 2) : s (x + y) = s x * s y := by
      have he : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases he x with rfl | rfl <;> rcases he y with rfl | rfl <;>
        simp [s, show (1 : ZMod 2) + 1 = 0 by decide]
    let χ : Multiplicative (ZMod 2) →* ℂˣ :=
      { toFun := fun x => s x.toAdd
        map_one' := by simp [s]
        map_mul' := fun x y => hs x.toAdd y.toAdd }
    exact ⟨χ, by simp [χ, s]⟩

private theorem integer_values (z : ℂˣ) :
    ∃ χ : Multiplicative ℤ →* ℂˣ, χ (ofAdd 1) = z := by
  let χ : Multiplicative ℤ →* ℂˣ :=
    { toFun := fun x => z ^ x.toAdd
      map_one' := zpow_zero z
      map_mul' := fun x y => zpow_add z x.toAdd y.toAdd }
  exact ⟨χ, zpow_one z⟩

private theorem trivial_ker {W M : Type} [Group W] [AddCommGroup M] :
    (trivial ℤ W M).ker = ⊤ := by
  exact top_unique (fun _ _ => rfl)

variable {F : Type} [Field F] [NumberField F]

/-- Trivial action is compatible with conjugation when the given centre
centralizes the entire extension. -/
private def fixedModel {m : ℕ} {B : Subgroup (ComplexGL m × Gal(AlgebraicClosure F/F))}
    {Z : Subgroup (ComplexGL m)} {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    (E : Z ≃* (Multiplicative M →* ℂˣ))
    (hE : IsInducing (fun z : Z => fun x : M => E z (ofAdd x)))
    (hc : Z ≤ (Subgroup.centralizer (B : Set (ComplexGL m × Gal(AlgebraicClosure F/F)))).comap
      (MonoidHom.inl _ (Gal(AlgebraicClosure F/F)))) :
    CentreModel (F := F) (MonoidHom.id _) B Z where
  M := M
  ρ := trivial ℤ _ _
  smooth := by
    rw [trivial_ker, Subgroup.coe_top]
    exact isOpen_univ
  eval := E
  inducing := hE
  action b hb z := by
    refine ⟨z, ?_, fun _ => rfl⟩
    have he : b.1 * z.val = z.val * b.1 :=
      congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp (hc z.property) b hb)
    rw [he, mul_inv_cancel_right]

private theorem split_integer {W : Type} [Group W] :
    let ρ := trivial ℤ W ℤ
    let T := Submodule.torsion ℤ (Coinvariants ρ)
    ∃ u : (Coinvariants ρ ⧸ T) ≃ₗ[ℤ] ℤ, ∀ x, u (T.mkQ (Coinvariants.mk ρ x)) = x := by
  intro ρ T
  have hk : Coinvariants.ker ρ = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact sub_self x
  let e : Coinvariants ρ ≃ₗ[ℤ] ℤ := Submodule.quotEquivOfEqBot _ hk
  have ht : T = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    unfold T at hx
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨a, ha⟩ := hx
    change a.val • x = 0 at ha
    change x = 0
    apply e.injective
    rw [map_zero]
    apply (smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).mp
    rw [← map_smul, ha, map_zero]
  exact ⟨(T.quotEquivOfEqBot ht).trans e, fun _ => rfl⟩

private theorem neg_semisimple {X : Type} [AddCommGroup X] (e : X ≃ₗ[ℤ] ℤ) :
    let d := (LinearEquiv.neg ℤ (M := X)).toLinearMap - 1
    ∀ x, d (d x) = 0 → d x = 0 := by
  intro d x h
  change -(d x) - d x = 0 at h
  apply e.injective
  replace h := congrArg e h
  rw [map_sub, map_neg, map_zero] at h
  rw [map_zero]
  omega

private theorem scalar_image (g : ComplexGL (n + n)) :
    (∃ z : ℂˣ, g = Doubling.graph θ (GeneralLinearGroup.scalar (Fin n) z)) ↔
    ∃ χ : Multiplicative ℤ →* ℂˣ,
      Doubling.graph θ (GeneralLinearGroup.scalar (Fin n) (χ (ofAdd 1))) = g := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨χ, rfl⟩ := integer_values z
    exact ⟨χ, rfl⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨_, rfl⟩

private theorem sign_image (g : ComplexGL (n + n)) :
    (g = 1 ∨ g = Doubling.graph θ (-1)) ↔
    ∃ χ : Multiplicative (ZMod 2) →* ℂˣ,
      Doubling.graph θ (GeneralLinearGroup.scalar (Fin n) (χ (ofAdd 1))) = g := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, by rw [MonoidHom.one_apply, map_one, map_one]⟩
    · obtain ⟨χ, hχ⟩ := (sign_values (-1)).mpr (Or.inr rfl)
      exact ⟨χ, by rw [hχ, scalar_neg_one]⟩
  · rintro ⟨χ, rfl⟩
    rcases (sign_values _).mp ⟨χ, rfl⟩ with h | h
    · exact Or.inl (by rw [h, map_one, map_one])
    · exact Or.inr (by rw [h, scalar_neg_one])

/-- The scalar and sign centres in their cyclic character coordinates. -/
theorem evenGLCentres : EvenGLCentresStatement := by
  intro F _ _ n hn he R hR
  obtain ⟨_, hgeom, hg, hh, hG, hH⟩ := (evenGLDatum F n hn he).2 R hR
  obtain ⟨E, hE, hEt⟩ := cyclic_coordinates hn R.continuous (center R.L.toMatrixLGroup)
    (1 : ℤ) (fun m => ⟨m, by simp⟩) (fun g => by
      rw [hg]
      exact (hG g).trans (scalar_image (θ := R.θ) g))
  obtain ⟨E', hE', hEt'⟩ := cyclic_coordinates hn R.continuous (centreH R.D)
    (1 : ZMod 2) (fun m => by simpa only [zsmul_one] using ZMod.intCast_surjective m)
    (fun g => by
      rw [hh]
      exact (hH g).trans (sign_image (θ := R.θ) g))
  let G := fixedModel (F := F) (B := R.L.group) E hEt (hg.le.trans inf_le_right)
  let H := fixedModel (F := F) (B := R.D.group) E' hEt' (hh.le.trans inf_le_right)
  obtain ⟨u, hu⟩ := split_integer (W := Gal(AlgebraicClosure F/F))
  have htw (z : center R.L.toMatrixLGroup) :
      (z⁻¹).val = R.L.twist * z.val * R.L.twist⁻¹ := by
    let x : ComplexGL (n + n) := z.val
    change x⁻¹ = Doubling.swap n * x * (Doubling.swap n)⁻¹
    have hx : Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) (E z (ofAdd 1))) = x := hE z
    rw [← hx, Doubling.graph_conj R.involutive, hR.2, twist_scalar_matrix, map_inv, map_inv]
  let A : GlobalData F R.D :=
    { elliptic := hgeom.1
      cocycle := R.trivial ▸ R.D.isCocycle
      projection := MonoidHom.id _
      continuous := continuous_id
      dense := denseRange_id
      G := G
      H := H
      pull := LinearEquiv.neg ℤ
      twist := fun z => ⟨z⁻¹, htw z, fun m => by
        change G.eval z⁻¹ (ofAdd m) = G.eval z (ofAdd (-m))
        rw [map_inv, MonoidHom.inv_apply, ofAdd_neg, map_inv]⟩
      θ := LinearEquiv.neg ℤ
      descends := fun m => (map_neg G.splitMap m).symm
      semisimple := neg_semisimple u }
  exact ⟨A, rfl, trivial_ker, trivial_ker, LinearEquiv.refl ℤ ℤ, LinearEquiv.refl ℤ (ZMod 2),
    hE, hE', fun _ => rfl, u, hu⟩

end Langlands.Stabilization.Coefficient
