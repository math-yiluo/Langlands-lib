import Langlands.Covering.KazhdanPatterson.KPSegmentSocleUniformJacquet

/-!
# The uniform Jacquet module of a segment socle for a step of either sign

The Library's computation of the uniform Jacquet module of a strong socle of the induction of a
segment tensor assumes a positive step `s`. Only one ingredient depends on the sign: the lift of
a scalar of absolute value below one, raised to the coefficient exponent, acts on the `j`th
member `ρ ν ^ (s (a + j))` by `α β ^ j` with `0 < β < 1`. For a negative step the same holds for
the lift of a scalar of absolute value above one. This module records that eigenvalue lemma for
every nonzero step and the resulting socle computation.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

section Eigenvalues

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] [Countable A]
  {G : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r : ℕ, LocalSplitData (projection (G r))}
  {ε : FaithfulCoefficientCharacter A}

/-- In a segment of negative step, the lift of a scalar of absolute value above one, raised to
the coefficient exponent, acts on the `j`th member by `α * β ^ j` for a nonzero `α` and a real
`0 < β < 1`. -/
theorem KPSegment.exists_geometric_scalarPower_eigenvalues_of_neg
    (Δ : KPSegment.{uF, uA, uV} G D ε) (e : ℕ) (he : e ≠ 0)
    (hexp : ∀ a : A, a ^ e = 1) (a : Fˣ)
    (ha : 1 < LocalField.residueNormalizedAbsoluteValue F (a : F))
    (hstep : Δ.exponent < 0)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) :
    ∃ (α : ℂ) (β : ℝ), α ≠ 0 ∧ 0 < β ∧ β < 1 ∧
      letI := (D Δ.rank).topology
      ∀ (j : ℕ) (v : (Δ.member j).obj),
        (Δ.member j).obj.representation (coverScalarPower (G Δ.rank) e a) v =
          (α * (β : ℂ) ^ j) • v := by
  let : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  obtain ⟨χ, hχ⟩ :=
    exists_centralCharacter_of_irreducible_localCover (G Δ.rank) (D Δ.rank) Δ.base.obj hbase
  let s : Subgroup.center (G Δ.rank).Extension :=
    ⟨coverScalarPower (G Δ.rank) e a, coverScalarPower_mem_center (G Δ.rank) e hexp a⟩
  let x := LocalField.residueNormalizedAbsoluteValue F (determinant (projection (G Δ.rank) s) : F)
  have hx : x = (LocalField.residueNormalizedAbsoluteValue F (a : F) ^ e) ^ Δ.rank := by
    change LocalField.residueNormalizedAbsoluteValue F
      (determinant (projection (G Δ.rank) (coverScalarPower (G Δ.rank) e a)) : F) = _
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, AbsoluteValue.map_pow,
      AbsoluteValue.map_pow]
  have hx₁ : 1 < x := by
    rw [hx]
    exact one_lt_pow₀ (one_lt_pow₀ ha he) Δ.rank_pos.ne'
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  let β : ℝ := x ^ Δ.exponent
  let α : ℂ := (χ s : ℂ) * ((x ^ (Δ.exponent * (Δ.start : ℝ)) : ℝ) : ℂ)
  have hβ₀ : 0 < β := Real.rpow_pos_of_pos hx₀ _
  have hβ₁ : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx₁ hstep
  refine ⟨α, β, mul_ne_zero (Units.ne_zero (χ s))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx₀ _).ne'), hβ₀, hβ₁, ?_⟩
  change ∀ (j : ℕ) (v : Δ.base.obj),
    (kpRealPowerCharacter (projection (G Δ.rank)) (Δ.exponent * ((Δ.start : ℝ) + j)) s : ℂ) •
      Δ.base.obj.representation s v = (α * (β : ℂ) ^ j) • v
  intro j v
  rw [hχ s v, smul_smul, coe_kpRealPowerCharacter]
  congr 1
  change ((x ^ (Δ.exponent * ((Δ.start : ℝ) + j)) : ℝ) : ℂ) * (χ s : ℂ) =
    (χ s : ℂ) * ((x ^ (Δ.exponent * (Δ.start : ℝ)) : ℝ) : ℂ) * ((x ^ Δ.exponent : ℝ) : ℂ) ^ j
  have hsplit : x ^ (Δ.exponent * ((Δ.start : ℝ) + j)) =
      x ^ (Δ.exponent * (Δ.start : ℝ)) * (x ^ Δ.exponent) ^ j := by
    rw [mul_add, Real.rpow_add hx₀, ← Real.rpow_natCast (x ^ Δ.exponent) j,
      ← Real.rpow_mul hx₀.le]
  rw [hsplit, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- In a segment of nonzero step, the lift of some scalar, raised to the coefficient exponent,
acts on the `j`th member by `α * β ^ j` for a nonzero `α` and a real `0 < β < 1`: a scalar of
absolute value below one for a positive step, and its inverse for a negative step. -/
theorem KPSegment.exists_geometric_scalarPower_eigenvalues_of_ne_zero
    (Δ : KPSegment.{uF, uA, uV} G D ε) (e : ℕ) (he : e ≠ 0)
    (hexp : ∀ a : A, a ^ e = 1) (hstep : Δ.exponent ≠ 0)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) :
    ∃ (a : Fˣ) (α : ℂ) (β : ℝ), α ≠ 0 ∧ 0 < β ∧ β < 1 ∧
      letI := (D Δ.rank).topology
      ∀ (j : ℕ) (v : (Δ.member j).obj),
        (Δ.member j).obj.representation (coverScalarPower (G Δ.rank) e a) v =
          (α * (β : ℂ) ^ j) • v := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  rcases hstep.lt_or_gt with hneg | hpos
  · have ha₀ : 0 < LocalField.residueNormalizedAbsoluteValue F (a : F) :=
      (LocalField.residueNormalizedAbsoluteValue F).pos_iff.mpr (Units.ne_zero a)
    have ha' : 1 < LocalField.residueNormalizedAbsoluteValue F ((a⁻¹ : Fˣ) : F) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact (one_lt_inv₀ ha₀).mpr ha
    exact ⟨a⁻¹, Δ.exists_geometric_scalarPower_eigenvalues_of_neg e he hexp a⁻¹ ha' hneg hbase⟩
  · exact ⟨a, Δ.exists_geometric_scalarPower_eigenvalues e he hexp a ha hpos hbase⟩

end Eigenvalues

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "Iₛ" => BlockShape.leviRootSubsetEquiv Δ.degree Δ.shape
local notation "hBₛ" => kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape
local notation "eₛ" => kpShapeLeviEquiv (G Δ.degree) (D Δ.degree) Iₛ hBₛ

set_option maxHeartbeats 4000000 in
/-- Central block scalar powers in the uniform root-subset Levi acting on each word by geometric
scalars of the corresponding members, for a segment of nonzero step. -/
theorem KPSegment.exists_blockScalarStandard_of_ne_zero [NeZero n]
    (hstep : Δ.exponent ≠ 0)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ) :
    letI := (D Δ.degree).topology
    ∃ (α : ℂ) (β : ℝ) (zC : Fin Δ.length → Subgroup.center (kpStandardLevi (G Δ.degree) Iₛ)),
      α ≠ 0 ∧ 0 < β ∧ β < 1 ∧
      (∀ e (i : Fin Δ.length) v, (kpUniformWord Δ.rank_pos (G Δ.degree) (D Δ.degree)
        (SmoothRep.pullback eₛ τ.obj) e).representation ((zC i : kpStandardLevi (G Δ.degree) Iₛ)) v =
          (α * (β : ℂ) ^ (e i).val) • v) ∧
      (∀ k (hk : k + 1 < Δ.length) (i : Fin Δ.length), i.val ≠ k → i.val ≠ k + 1 →
        ∀ g : kpStandardLevi (G Δ.degree)
          (BlockShape.leviRootSubsetEquiv Δ.degree (BlockShape.adjacentMerge Δ.shape k hk)),
        Commute (g : (G Δ.degree).Extension)
          (((zC i : kpStandardLevi (G Δ.degree) Iₛ)) : (G Δ.degree).Extension)) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨a, α, β, hα, hβ₀, hβ₁, hmember⟩ :=
    Δ.exists_geometric_scalarPower_eigenvalues_of_ne_zero n hn0 hA hstep hbase
  refine ⟨α, β, fun i => ⟨_, Δ.blockScalarStandard_mem_center hA K H c D ε m a i⟩, hα, hβ₀, hβ₁,
    fun e i v => Δ.uniformWord_blockScalarPower_action hn hA K H c D ε m ω τ hτ a α β hmember e i v,
    fun k hk i hi₁ hi₂ g => Δ.blockScalarStandard_commute hA K H c D ε m a k hk i hi₁ hi₂ g⟩

set_option maxHeartbeats 4000000 in
/-- For a segment of nonzero step with irreducible quasicuspidal base, the normalized Jacquet
module along the uniform shape of a strong socle of the induction of a segment tensor is
equivalent to that tensor, provided the relative induction of the tensor to every adjacent
merge is reducible. -/
theorem KPSegment.socle_uniformJacquet_nonempty_equiv_of_ne_zero [NeZero n]
    (hstep : Δ.exponent ≠ 0)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ)
    (hred : letI := (D Δ.degree).topology; ∀ k (hk : k + 1 < Δ.length),
      ¬ ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn
        (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk)).obj
          (SmoothRep.pullback eₛ τ.obj)).IsIrreducible)
    (Z : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε)
    (hZ : letI := (D Δ.degree).topology; Classification.IsIrreducibleSocle
      ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ).obj.representation
      Z.obj.representation) :
    letI := (D Δ.degree).topology
    Nonempty (((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj Z).obj.representation.Equiv
      τ.obj.representation) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup (G Δ.degree).Extension := (D Δ.degree).isTopologicalGroup
  -- the inducing representation on the root-subset Levi
  have hAirr : (SmoothRep.pullback eₛ τ.obj).IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ.obj.representation
      (eₛ).toMulEquiv).mpr hτ.1
  have hFactors : ∀ i : Fin Δ.shape.length,
      letI := (D (Δ.shape.size i)).topology
      IsKPQuasicuspidal (G (Δ.shape.size i)) (D (Δ.shape.size i)) hn
        (Δ.factors i).obj.representation := fun i =>
    IsKPQuasicuspidal.realPowerTwist (G Δ.rank) (D Δ.rank) hn _ hquasi _
  have hCus : IsKPStandardCuspidal (G Δ.degree) (D Δ.degree) hn Iₛ (SmoothRep.pullback eₛ τ.obj) :=
    isKPStandardCuspidal_of_shape (G Δ.degree) (D Δ.degree) hn Iₛ hBₛ τ.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := hFactors))
  -- separating central elements
  obtain ⟨α, β, zC, hα, hβ₀, hβ₁, hW, hcomm⟩ :=
    Δ.exists_blockScalarStandard_of_ne_zero hn hA K H c D ε hstep hbase m ω τ hτ
  obtain ⟨hz, hf, hfz, hgy, hgswap, hgsep⟩ := exists_word_separation_of_blockScalars
    (fun e => (kpUniformWord Δ.rank_pos (G Δ.degree) (D Δ.degree)
      (SmoothRep.pullback eₛ τ.obj) e).representation) zC hα hβ₀ hβ₁ hW
  have hy : ∀ k (hk : k + 1 < Δ.length) (g : kpStandardLevi (G Δ.degree)
      (BlockShape.leviRootSubsetEquiv Δ.degree (BlockShape.adjacentMerge Δ.shape k hk))),
      Subgroup.inclusion (kpStandardLevi_mono (G Δ.degree)
          (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk))
          (centralWordTest zC (singletonWordWeight Δ.length k) : kpStandardLevi (G Δ.degree) Iₛ) * g =
        g * Subgroup.inclusion (kpStandardLevi_mono (G Δ.degree)
          (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk))
          (centralWordTest zC (singletonWordWeight Δ.length k) : kpStandardLevi (G Δ.degree) Iₛ) := by
    intro k hk g
    have hc := centralWordTest_commute zC (singletonWordWeight Δ.length k)
      (g : (G Δ.degree).Extension) (fun i hw => by
        have hi : ¬ (i.val = k ∨ i.val = k + 1) := fun hi => hw (by simp [singletonWordWeight, hi])
        exact hcomm k hk i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) g)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inclusion]
    exact hc.eq.symm
  -- the strong socle on the root-subset side
  let eW := kpWholeLeviEquiv (G Δ.degree) (D Δ.degree)
  have hZ' : Classification.IsIrreducibleSocle
      ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn (Finset.subset_univ Iₛ)).obj
        (SmoothRep.pullback eₛ τ.obj)).representation
      (SmoothRep.pullback eW Z.obj).representation :=
    (hZ.comp_groupMulEquiv eW.toMulEquiv).of_equiv
      (SmoothRep.equivOfIso (kpNormalizedInductionShapeIso (G Δ.degree) (D Δ.degree) hn ε Iₛ
        hBₛ τ))
  obtain ⟨φ⟩ := kpUniformSocle_jacquet_nonempty_equiv Δ.rank_pos (G Δ.degree) (D Δ.degree) hn
    (SmoothRep.pullback eₛ τ.obj) hAirr hCus _ hz _ hf hfz
    (fun k _ => (centralWordTest zC (singletonWordWeight Δ.length k) : kpStandardLevi (G Δ.degree) Iₛ))
    hy (fun k _ => geometricWordScalar α β (singletonWordWeight Δ.length k))
    (fun k _ e v => hgy k e v) hgswap hgsep hred _ hZ'
  let eJ := SmoothRep.equivOfIso (kpNormalizedJacquetShapeIso (G Δ.degree) (D Δ.degree) hn ε Iₛ
    hBₛ Z)
  exact ⟨equivOfCompMulEquiv (eₛ).toMulEquiv (eJ.trans φ)⟩

end Langlands.KazhdanPatterson
