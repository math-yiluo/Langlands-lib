import Langlands.Stabilization.Conventions.ProjectedHeight
import Langlands.Stabilization.Conventions.LeviHeightProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof

/-! # Invariant coordinates of the spectral projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme
open TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u

private theorem cycle_fixed {D : Type*} [AddCommGroup D] (T : D →+ D) {n : ℕ} (x : D)
    (hx : T^[n] x = x) : T (∑ i ∈ Finset.range n, T^[i] x) =
      ∑ i ∈ Finset.range n, T^[i] x := by
  rw [map_sum]
  apply add_right_cancel (b := x)
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, hx] using
    (Finset.sum_range_succ' (fun i => T^[i] x) n).symm.trans
      (Finset.sum_range_succ (fun i => T^[i] x) n)

private theorem cycle_eval {D C : Type*} [AddCommGroup D] [AddCommGroup C] (T : D →+ D)
    (e : D →+ C) (he : ∀ x, e (T x) = e x) (n : ℕ) (x : D) :
    e (∑ i ∈ Finset.range n, T^[i] x) = n • e x := by
  have hi (i : ℕ) : e (T^[i] x) = e x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', he, ih]
  simp only [map_sum, hi, Finset.sum_const, Finset.card_range]

variable {k : Type} [Field k] [NumberField k] {M : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {hM : IsConnectedReductive M}
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (B : Datum hM A) (δ : M ≅ M)

local notation "D" => RealCharacterDual k M

private theorem pullback_eq (hθ : ∀ x, B.θ x = AdelicGroupPoints.map k M M δ.hom x)
    (L : D) (χ : rationalCharacters M) :
    B.θa L χ = L (characterRestrict δ.hom χ) := by
  let e := positiveCentreLogEquiv k M hM
  let x := e.symm (Multiplicative.ofAdd L)
  have h : characterLog k M x.val = L := by
    change characterLogHom k M x.val = Multiplicative.ofAdd L
    rw [← positiveCentreLogEquiv_apply k M hM]
    exact e.apply_symm_apply _
  rw [← h, ← B.log_θ, hθ, characterLog_map]
  rfl

omit [NumberField k] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] in
private theorem dual_detects (h : IsConnectedReductive M) (χ ψ : rationalCharacters M)
    (he : ∀ L : D, L χ = L ψ) : χ = ψ := by
  let : Module.Free ℤ (rationalCharacters M) := (rationalCharacterLattice k M h).1
  let b := Module.Free.chooseBasis ℤ (rationalCharacters M)
  apply b.repr.injective
  ext i
  have hi := he ((Int.castAddHom ℝ).comp (b.coord i).toAddMonoidHom)
  change ((b.repr χ i : ℤ) : ℝ) = ((b.repr ψ i : ℤ) : ℝ) at hi
  exact_mod_cast hi

private theorem project_iff (hθ : ∀ x, B.θ x = AdelicGroupPoints.map k M M δ.hom x)
    (Y : A) (L : D) : Y = B.project L ↔
      ∀ χ : invariantCharacter δ, B.embed Y χ.val = L χ.val := by
  obtain ⟨n, hn, hper⟩ := B.periodic
  let T := B.θa.toAddMonoidHom
  let R := characterRestrict δ.hom
  have hT (X : D) : T^[n] X = X := by
    change (⇑B.θa)^[n] X = X
    rw [← Module.End.pow_apply, hper]
    rfl
  have hR (χ : rationalCharacters M) : R^[n] χ = χ := by
    apply dual_detects hM
    intro X
    have ht (i : ℕ) (ψ : rationalCharacters M) : T^[i] X ψ = X (R^[i] ψ) := by
      induction i generalizing ψ with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply' T, Function.iterate_succ_apply R]
        exact (pullback_eq B δ hθ _ ψ).trans (ih _)
    rw [← ht, hT]
  have cancel (x y : ℝ) (hxy : n • x = n • y) : x = y := by
    rw [nsmul_eq_mul, nsmul_eq_mul] at hxy
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') hxy
  have hproj (χ : invariantCharacter δ) : B.embed (B.project L) χ.val = L χ.val := by
    let s := ∑ i ∈ Finset.range n, T^[i] L
    have hs : s ∈ LinearMap.range B.embed := by
      rw [B.range_embed, LinearMap.mem_ker]
      exact sub_eq_zero.mpr (cycle_fixed T L (hT L)).symm
    have hsp : B.embed (B.project s) = s := by
      obtain ⟨y, hy⟩ := hs
      rw [← hy, B.project_embed]
    have hp : B.project s = n • B.project L :=
      cycle_eval T B.project.toLinearMap.toAddMonoidHom B.project_θ n L
    rw [hp, map_nsmul] at hsp
    let ev := (dualEval k M χ.val).toAddMonoidHom
    have hev (X : D) : ev (T X) = ev X := by
      change B.θa X χ.val = X χ.val
      rw [pullback_eq B δ hθ, χ.property]
    apply cancel
    change n • ev (B.embed (B.project L)) = n • ev L
    rw [← map_nsmul, hsp]
    exact cycle_eval T ev hev n L
  constructor
  · rintro rfl
    exact hproj
  · intro h
    have he (y : A) (χ : rationalCharacters M) : B.embed y (R χ) = B.embed y χ := by
      have hy : B.embed y ∈ LinearMap.ker (1 - B.θa) := by
        rw [← B.range_embed]
        exact LinearMap.mem_range_self _ _
      have hf : B.θa (B.embed y) = B.embed y :=
        (sub_eq_zero.mp (LinearMap.mem_ker.mp hy)).symm
      exact (pullback_eq B δ hθ _ χ).symm.trans (DFunLike.congr_fun hf χ)
    have hsame : B.embed Y = B.embed (B.project L) := by
      apply AddMonoidHom.ext
      intro χ
      let ψ : invariantCharacter δ := ⟨_, cycle_fixed R χ (hR χ)⟩
      apply cancel
      exact (cycle_eval R (B.embed Y) (he Y) n χ).symm.trans
        (((h ψ).trans (hproj ψ).symm).trans (cycle_eval R (B.embed (B.project L)) (he _) n χ))
    exact (B.project_embed Y).symm.trans ((congrArg B.project hsame).trans (B.project_embed _))

/-- The normalized discrete height is characterized by the MW projected sum
and agrees with the projected Iwasawa formula. -/
theorem projectedHeight : ProjectedHeightStatement.{u} := by
  intro k _ _ M _ _ hM A _ _ _ B δ hθ
  have hh (m : AdelicGroupPoints k M) : B.height m = B.project (characterLog k M (m * B.a)) := by
    rw [Datum.height, characterLog_mul, add_comm]
  refine ⟨project_iff B δ hθ, ?_, ?_, ?_, ?_⟩
  · intro Y m
    rw [hh, project_iff B δ hθ]
    exact forall_congr' fun χ => by rw [(leviHeight k M δ (m * B.a)).2.2.2.1 χ]
  · intro G P U _ _ p _ K hK hU iU l q hq u₀ m r hr
    rw [hK.realCharacterDualMap_height_eq hU iU l q hq u₀ (m * B.a) hr, hh]
  · rintro rfl m
    have h : B.embed (B.height m) = characterLog k M (m * B.a) := by
      apply AddMonoidHom.ext
      intro χ
      have hc : characterRestrict (𝟙 M) χ = χ := by rw [characterRestrict_id]; rfl
      exact (project_iff B _ hθ _ _).mp (hh m) ⟨χ, hc⟩
    exact ⟨h, fun ha => by rw [h, ha, mul_one]⟩
  · intro hcanon
    ext g
    constructor
    · rintro ⟨Y, rfl⟩
      exact ⟨B.lift_mem Y, B.theta_lift hcanon Y⟩
    · rintro ⟨hg, he⟩
      have hmem : characterLog k M g ∈ LinearMap.range B.embed := by
        rw [B.range_embed, LinearMap.mem_ker]
        apply sub_eq_zero.mpr
        change characterLog k M g = B.θa (characterLog k M g)
        rw [← B.log_θ, he]
      obtain ⟨Y, hY⟩ := hmem
      refine ⟨Y, ?_⟩
      have eq : (⟨B.lift Y, B.lift_mem Y⟩ : canonicalSubgroup k M) = ⟨g, hg⟩ := by
        apply (positiveCentreLogEquiv k M hM).injective
        rw [positiveCentreLogEquiv_apply, positiveCentreLogEquiv_apply]
        exact congrArg Multiplicative.ofAdd ((B.log_lift Y).trans hY)
      exact congrArg Subtype.val eq

end Langlands.Stabilization.Conventions
