import Langlands.Endoscopy.Weighted.PairedLabelling
import Langlands.Endoscopy.Weighted.PairedParameterProof

/-! # The graph of the nonstandard map on stable labels -/

noncomputable section
open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w s

section Flags

variable {A B : BasedDatum} {ψ : Isogeny A B} {K : Type*} [Field K]

private theorem cancel_nat {n : ℕ} (h : IsUnit (n : K)) {x y : K}
    (he : n • x = n • y) : x = y := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ h.ne_zero he

private theorem units_product (h : ToralUnits ψ K) :
    IsUnit ((↑(firstIndex ψ * secondIndex ψ) : K)) := by
  rw [Nat.cast_mul]
  exact h.1.mul h.2.1

private theorem clear_forward (h : ToralUnits ψ K) (X : ToralPoint A K)
    {x : B.X} {y : A.X} {n : ℕ} (hx : ratMap A.X y = n • ψ.pull (ratMap B.X x)) :
    n • toralTransport ψ K h X x = X y := by
  rw [← map_nsmul]
  exact toralTransport_eval h X (by rw [map_nsmul, map_nsmul, hx])

private theorem clear_backward (h : ToralUnits ψ K) (X : ToralPoint A K)
    {y : A.X} {x : B.X} {n : ℕ} (hx : ratMap B.X x = n • ψ.pull.symm (ratMap A.X y)) :
    n • X y = toralTransport ψ K h X x := by
  rw [← map_nsmul]
  exact (toralTransport_eval h X (by rw [hx, map_nsmul, LinearEquiv.apply_symm_apply,
    map_nsmul])).symm

private theorem rat_apply {L : Type*} [AddCommGroup L] (a : L ≃ₗ[ℤ] L) (x : L) :
    ratMap L (a x) = a.baseChange ℤ ℚ _ _ (ratMap L x) := by
  change (1 : ℚ) ⊗ₜ[ℤ] a x = a.baseChange ℤ ℚ _ _ ((1 : ℚ) ⊗ₜ[ℤ] x)
  rw [LinearEquiv.baseChange_tmul]

private theorem commute_forward (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X)
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    {n : ℕ} {f : B.X →ₗ[ℤ] A.X}
    (hf : ∀ x, ratMap A.X (f x) = n • ψ.pull (ratMap B.X x)) (x : B.X) :
    a (f x) = f (b x) := by
  apply characterRatMap_injective A
  rw [rat_apply, hf, hf, map_nsmul, hab, rat_apply]

private theorem commute_backward (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X)
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    {n : ℕ} {g : A.X →ₗ[ℤ] B.X}
    (hg : ∀ y, ratMap B.X (g y) = n • ψ.pull.symm (ratMap A.X y)) (y : A.X) :
    b (g y) = g (a y) := by
  apply characterRatMap_injective B
  apply ψ.pull.injective
  rw [rat_apply, hg, hg, rat_apply, map_nsmul, map_nsmul, map_nsmul,
    ← hab, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (σ : B.I ≃ A.I) (hσ : ∀ j, MatchesRootLine ψ (σ j) j)

include hσ in
private theorem derived_iff (h : ToralUnits ψ K) (S : Set A.I) (Y : ToralPoint A K) :
    Y ∈ derivedToral S K ↔ toralTransport ψ K h Y ∈ derivedToral (σ ⁻¹' S) K := by
  obtain ⟨f, g, hf, hg⟩ := clearedCharacterMaps ψ
  constructor
  · intro hy x hx
    apply cancel_nat (units_product h)
    rw [clear_forward h Y (hf x), smul_zero]
    apply hy
    intro i hi
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [commute_forward _ _ (reflectionComparison ψ _ _ (hσ j)) hf, hx j hi]
  · intro hy y hy'
    apply cancel_nat (units_product h)
    rw [clear_backward h Y (hg y), smul_zero]
    apply hy
    intro j hj
    rw [commute_backward _ _ (reflectionComparison ψ _ _ (hσ j)) hg, hy' (σ j) hj]

private theorem strict_iff {X Y : Type*} {e : X → Y} (he : Function.Surjective e)
    {U V : Set X} {U' V' : Set Y} (hU : ∀ x, x ∈ U ↔ e x ∈ U')
    (hV : ∀ x, x ∈ V ↔ e x ∈ V') : U ⊂ V ↔ U' ⊂ V' := by
  rw [Set.ssubset_def, Set.ssubset_def]
  change ((∀ x, x ∈ U → x ∈ V) ∧ ¬ ∀ x, x ∈ V → x ∈ U) ↔
    ((∀ y, y ∈ U' → y ∈ V') ∧ ¬ ∀ y, y ∈ V' → y ∈ U')
  simp only [he.forall, hU, hV]

include hσ in
private theorem flag_iff (h : ToralUnits ψ K) (S : Set A.I) (V : Set (ToralPoint A K))
    (W : Set (ToralPoint B K)) (hV : ∀ Z, Z ∈ V ↔ toralTransport ψ K h Z ∈ W)
    (l : ToralLabel A K) : ToralFlag S V l ↔
      ToralFlag (σ ⁻¹' S) W (transportLabel ψ h l) := by
  induction l generalizing S V W with
  | nil =>
    exact (σ.surjective.preimage_injective.eq_iff (a := S) (b := ∅)).symm
  | cons x l ih =>
    obtain ⟨r, Z⟩ := x
    have hr : remainingRoots (σ ⁻¹' S) (toralTransport ψ K h Z) =
        σ ⁻¹' remainingRoots S Z := by
      ext j
      exact and_congr Iff.rfl (toralTransport_zero_iff h Z (hσ j)).symm
    have hd := derived_iff σ hσ h (remainingRoots S Z)
    simp only [transportLabel, List.map_cons, Prod.map_apply, ToralFlag, hr]
    rw [ne_eq, ne_eq, map_eq_zero_iff _ (toralTransport ψ K h).injective]
    exact and_congr Iff.rfl (and_congr (hV Z) (and_congr
      (strict_iff (toralTransport ψ K h).surjective hd hV) (ih _ _ _ hd)))

private theorem depths_iff (h : ToralUnits ψ K) (l : ToralLabel A K) (p : ℚ → Prop) :
    (∀ z ∈ l, p z.1) ↔ ∀ z ∈ transportLabel ψ h l, p z.1 := by
  constructor
  · intro hl z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hl x hx
  · intro hl z hz
    exact hl _ (List.mem_map_of_mem hz)

/-- Admissibility of the entire sequence is invariant under toral transport. -/
theorem transportLabel_admissible_iff (h : ToralUnits ψ K) (l : ToralLabel A K) :
    ToralAdmissible l ↔ ToralAdmissible (transportLabel ψ h l) := by
  obtain ⟨σ, hσ⟩ := exists_matching_lines ψ
  refine and_congr ?_ (and_congr ?_ (flag_iff σ hσ h Set.univ Set.univ Set.univ
    (fun _ => Iff.rfl) l))
  · exact depths_iff h l (fun r => ¬ ringChar K ∣ r.den)
  · rw [transportLabel, List.pairwise_map]
    rfl

end Flags

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type w} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ}

/-- Admissibility and all depth bounds descend through the label quotient. -/
theorem MapsLabelOrbits.admissible_inPiece_iff {K : Type*} [Field K]
    {h : ToralUnits ψ K} {f : LabelOrbit A M.first K ≃ LabelOrbit B M.second K}
    (hf : MapsLabelOrbits M h f) (z : LabelOrbit A M.first K) :
    (z.Admissible ↔ (f z).Admissible) ∧ ∀ r, z.InPiece r ↔ (f z).InPiece r := by
  have ht : Function.Surjective (transportLabel ψ h) :=
    List.map_surjective_iff.mpr (Function.surjective_id.prodMap (toralTransport ψ K h).surjective)
  constructor
  · unfold LabelOrbit.Admissible
    rw [ht.exists]
    exact exists_congr fun l => and_congr (by rw [← hf, f.injective.eq_iff])
      (transportLabel_admissible_iff h l)
  · intro r
    obtain ⟨l, rfl⟩ := labelOrbit_surjective M.first z
    rw [hf, labelOrbit_inPiece_iff, labelOrbit_inPiece_iff]
    exact depths_iff h l (fun t => r ≤ t)

variable {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {C : FieldFrame k F} {E : TameFrame C} {P : TameGrading E} {π : UnramifiedQuotient F Γ}

/-- Compatibility on the given parameter follows by transporting a witness of its label. -/
theorem PairedLabelling.commutes (D : PairedLabelling M π₀ P π)
    {hk : ToralUnits ψ (AlgebraicClosure k)}
    {f : LabelOrbit A M.first (AlgebraicClosure k) ≃ LabelOrbit B M.second (AlgebraicClosure k)}
    (hf : MapsLabelOrbits M hk f)
    {J : StableLabelSpace π₀ ρ.first M.first ≃ StableLabelSpace π₀ ρ.second M.second}
    (hJ : ∀ z, (J z).val = f z.val) (b) :
    D.second (D.transport b) = J (D.first b) := by
  obtain ⟨t, ht⟩ := (mapsToralOrbits_unique M D.tameUnits).exists
  have hs := ((pairedParameter ρ M π D.geometricUnits P π₀ D.tameUnits hk).2
    D.transport t f D.maps ht hf).1
  obtain ⟨a, ha, hl⟩ := (D.first_graph.2.1 b _).mpr rfl
  apply (D.second_graph.2.1 _ _).mp
  refine ⟨⟨t a.val, (ht.regular_iff _).mp a.property.1, (hs _).mp a.property.2⟩, ?_, ?_⟩
  · change E.geometricOrbit (t a.val) = _
    obtain ⟨X, hx⟩ := toralOrbit_surjective M.first a.val
    have hX : toralOrbit M.first (E.geometricPoint X) = b.val :=
      (congrArg E.geometricOrbit hx).trans ha
    rw [← D.maps b _ hX, ← hx, ht]
    exact congrArg (toralOrbit M.second) (toralTransport_postcomp D.tameUnits D.geometricUnits
      (E.tameField.val.toLinearMap.restrictScalars ℤ) X).symm
  · rw [hJ]
    exact (orbitLabel_iff P.graded ht hf _ _).mp hl

theorem pairedLabelling {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (hk : ToralUnits ψ (AlgebraicClosure k))
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : FieldFrame k F} {E : TameFrame C} {P : TameGrading E} {π : UnramifiedQuotient F Γ}
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {C' : FieldFrame k L} {E' : TameFrame C'} {Q : TameGrading E'} {π' : UnramifiedQuotient L Γ}
    (D : PairedLabelling M π₀ P π) (D' : PairedLabelling M π₀ Q π') :
    PairedLabellingStatement ρ M π₀ hk D D' := by
  obtain ⟨f, hf, huniq⟩ := mapsLabelOrbits_unique M hk
  obtain ⟨t, ht⟩ := (mapsToralOrbits_unique M D.tameUnits).exists
  have hs := ((pairedParameter ρ M π D.geometricUnits P π₀ D.tameUnits hk).2
    D.transport t f D.maps ht hf).2.1
  let J : StableLabelSpace π₀ ρ.first M.first ≃ StableLabelSpace π₀ ρ.second M.second :=
    f.subtypeEquiv fun z => and_congr (hf.admissible_inPiece_iff z).1 (hs z)
  have hJ (z) : (J z).val = f z.val := rfl
  have e := D.commutes hf hJ
  have e' := D'.commutes hf hJ
  have hi (z) (r) : z.val.InPiece r ↔ (J z).val.InPiece r :=
    (hf.admissible_inPiece_iff z.val).2 r
  have he (b c) : D.first b = D'.first c ↔
      D.second (D.transport b) = D'.second (D'.transport c) := by
    rw [e, e', J.injective.eq_iff]
  refine ⟨transportLabel_admissible_iff hk, ⟨J, ?_, hi, e, e'⟩, ?_, ?_, he, ?_⟩
  · intro g hg
    rw [huniq g hg]
    exact hJ
  · intro b
    rw [D.first_graph.2.2, D.second_graph.2.2, e, hi]
  · intro c
    rw [D'.first_graph.2.2, D'.second_graph.2.2, e', hi]
  · intro c
    obtain ⟨b, hb, hi'⟩ := D'.first_graph.matching D.first_graph c
    have hb' := (he b c).mp hb
    exact ⟨b, hb, hb', hi', by rw [D.second_graph.2.2, D'.second_graph.2.2, hb']⟩

end Langlands.Endoscopy.Weighted
