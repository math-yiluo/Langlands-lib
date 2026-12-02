import Langlands.AbelianScheme.Pinching.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Local generators for the twisted modules of a nodal curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace Function
open AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme.NodalNormalization

variable {k : Type u} [Field k]

private theorem top_le_preimage_of_mem {Z : Scheme.{u}} (s : Spec (.of k) ⟶ Z)
    {U : Z.Opens} (h : s default ∈ U) : ⊤ ≤ s ⁻¹ᵁ U := by
  intro x _
  exact (Subsingleton.elim default x) ▸ h

private theorem interpolate_points {Z : Scheme.{u}} (q : Z ⟶ Spec (.of k)) {W : Z.Opens}
    (hW : IsAffineOpen W) {J : Type} [Fintype J] (s : J → (Spec (.of k) ⟶ Z))
    (hs : ∀ j, s j ≫ q = 𝟙 _) (hm : ∀ j, s j default ∈ W)
    (hi : Function.Injective fun j ↦ s j default) (v : J → Γ(Spec (.of k), ⊤)) :
    ∃ f : Γ(Z, W), ∀ j, (s j).appLE W ⊤ (top_le_preimage_of_mem _ (hm j)) f = v j := by
  let S := Spec (.of k)
  let : Field Γ(S, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField k)).toField
  let ev (j : J) := (s j).appLE W ⊤ (top_le_preimage_of_mem _ (hm j))
  let l := q.appLE ⊤ W (by rw [Scheme.Hom.preimage_top]; exact le_top)
  have he (j : J) : l ≫ ev j = 𝟙 _ := by
    dsimp only [l, ev]
    rw [Scheme.Hom.appLE_comp_appLE]
    refine (Pinching.Map.appLE_eq_of_eq (hs j) _ le_rfl).trans ?_
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
  have surj (j : J) : Function.Surjective (ev j).hom := fun x ↦
    ⟨l x, congr($(he j) x)⟩
  let I (j : J) := RingHom.ker (ev j).hom
  have hI (j : J) : I j = (hW.primeIdealOf ⟨s j default, hm j⟩).asIdeal := by
    have H := IsAffineOpen.comap_primeIdealOf_appLE W hW ⊤ (isAffineOpen_top S)
      (top_le_preimage_of_mem _ (hm j)) (show (default : S) ∈ (⊤ : S.Opens) from trivial)
    have hb : ((isAffineOpen_top S).primeIdealOf ⟨default, trivial⟩).asIdeal = ⊥ :=
      Ideal.eq_bot_of_prime _
    have hh := congrArg PrimeSpectrum.asIdeal H
    change Ideal.comap (ev j).hom _ = _ at hh
    rw [hb, ← RingHom.ker_eq_comap_bot] at hh
    exact hh
  have coprime : Pairwise (IsCoprime on I) := by
    intro j j' hne
    let : (I j).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (surj j)
    let : (I j').IsMaximal := RingHom.ker_isMaximal_of_surjective _ (surj j')
    apply Ideal.isCoprime_of_isMaximal
    intro h
    rw [hI, hI] at h
    exact hne (hi (congrArg Subtype.val (hW.isoSpec.hom.homeomorph.injective (PrimeSpectrum.ext h))))
  let e (j : J) := RingHom.quotientKerEquivOfSurjective (surj j)
  obtain ⟨f, hf⟩ := Ideal.pi_quotient_surjective coprime (fun j ↦ (e j).symm (v j))
  refine ⟨f, fun j ↦ ?_⟩
  have hj := congrArg (e j) (hf j)
  simpa only [e, I, RingHom.quotientKerEquivOfSurjective_apply_mk, RingEquiv.apply_symm_apply] using hj

variable {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} (D : NodalNormalization p)

private abbrev ActiveBranch (V : X.Opens) (i : Fin D.numComponents) :=
  {be : Bool × Fin D.numNodes // D.branch be.1 be.2 = i ∧ D.pinchingOverField.τ be.2 default ∈ V}

private def activePoint {V : X.Opens} {i : Fin D.numComponents} (j : D.ActiveBranch V i) :
    Spec (.of k) ⟶ D.C i := j.2.1 ▸ D.point j.1.1 j.1.2

private theorem activePoint_comp {V : X.Opens} {i : Fin D.numComponents} (j : D.ActiveBranch V i) :
    D.activePoint j ≫ D.c i = 𝟙 _ := by
  rcases j with ⟨⟨b, e⟩, rfl, _⟩
  exact D.point_comp b e

private theorem activePoint_mem {V : X.Opens} {i : Fin D.numComponents} (j : D.ActiveBranch V i) :
    D.activePoint j default ∈ D.ν i ⁻¹ᵁ V := by
  rcases j with ⟨⟨b, e⟩, rfl, hm⟩
  change D.ν (D.branch b e) (D.point b e default) ∈ V
  rw [← Scheme.Hom.comp_apply, show D.point b e ≫ D.ν (D.branch b e) = _ from
    D.pinchingOverField.σ_π b e]
  exact hm

private theorem activePoint_injective {V : X.Opens} {i : Fin D.numComponents} :
    Function.Injective fun j : D.ActiveBranch V i ↦ D.activePoint j default := by
  have lift {i : Fin D.numComponents} (j : D.ActiveBranch V i) :
      (⟨i, D.activePoint j default⟩ : Σ l, D.C l) =
        ⟨D.branch j.1.1 j.1.2, D.point j.1.1 j.1.2 default⟩ := by
    rcases j with ⟨⟨b, e⟩, rfl, _⟩
    rfl
  intro j j' eq
  change D.activePoint j default = D.activePoint j' default at eq
  apply Subtype.ext
  apply D.injective_point
  change (⟨_, _⟩ : Σ l, D.C l) = ⟨_, _⟩
  rw [← lift j, ← lift j', eq]

private theorem exists_branch_selector {V : X.Opens} (hV : IsAffineOpen V) (j : Fin D.numNodes) :
    ∃ a : ∀ i, Γ(D.C i, D.ν i ⁻¹ᵁ V), ∀ b e (he : D.pinchingOverField.τ e default ∈ V),
      (D.point b e).appLE _ ⊤ ((top_le_preimage_of_mem _ he).trans
        (D.pinchingOverField.N_le b e V)) (a _) = if (b, e) = (true, j) then 1 else 0 := by
  classical
  have aux (i : Fin D.numComponents) := by
    let : IsFinite (D.ν i) := D.isFinite i
    exact interpolate_points (D.c i) (hV.preimage (D.ν i)) (D.activePoint (V := V))
      D.activePoint_comp D.activePoint_mem D.activePoint_injective
      (fun z : D.ActiveBranch V i ↦ if z.1 = (true, j) then 1 else 0)
  choose a ha using aux
  refine ⟨a, fun b e he ↦ ?_⟩
  exact ha (D.branch b e) ⟨(b, e), rfl, he⟩

variable (T : Over (Spec (.of k)))

private theorem exists_lifts_of_units {V : X.Opens} (hV : IsAffineOpen V)
    (w : Fin D.numNodes → Γ(T.left, ⊤)ˣ) :
    let P := D.pinching T
    let U := (pullback.fst p T.hom) ⁻¹ᵁ V
    ∃ a : ∀ i, Γ(P.C i, P.π i ⁻¹ᵁ U),
      (∀ e, P.ev false e U (a _) = 1) ∧
      (∀ e, P.ev true e U (a _) = P.tw (P.unitValues w) e U) := by
  classical
  let P := D.pinching T
  let F := D.pinchingToField T
  let U := F.f ⁻¹ᵁ V
  choose a ha using D.exists_branch_selector hV
  have ha' (j : Fin D.numNodes) (b : Bool) (e : Fin D.numNodes) :
      P.ev b e U (F.componentApp _ V (a j _)) = if (b, e) = (true, j) then 1 else 0 := by
    rw [F.ev_componentApp]
    by_cases h : D.pinchingOverField.τ e default ∈ V
    · have hl := (top_le_preimage_of_mem _ h).trans (D.pinchingOverField.N_le b e V)
      have he : (D.point b e).appLE _ ⊤ hl ≫ (Spec (.of k)).presheaf.map (homOfLE le_top).op =
          D.pinchingOverField.ev b e V := by
        exact (D.point b e).appLE_map hl (homOfLE le_top).op
      rw [← he, CommRingCat.comp_apply, ha j b e h]
      split_ifs <;> simp
    · have hb : D.pinchingOverField.N e V = ⊥ := bot_unique fun x hx ↦
        (h ((Subsingleton.elim x default) ▸ hx)).elim
      have : Subsingleton Γ(Spec (.of k), D.pinchingOverField.N e V) := hb ▸ inferInstance
      split_ifs with hbe
      · rw [Subsingleton.elim (D.pinchingOverField.ev b e V (a j _)) 1, map_one]
      · rw [Subsingleton.elim (D.pinchingOverField.ev b e V (a j _)) 0, map_zero]
  let ρ (i : Fin D.numComponents) : Γ(T.left, ⊤) ⟶ Γ(P.C i, P.π i ⁻¹ᵁ U) :=
    (pullback.snd (D.c i) T.hom).appLE ⊤ (P.π i ⁻¹ᵁ U) (by rw [Scheme.Hom.preimage_top]; exact le_top)
  let res (e : Fin D.numNodes) : Γ(T.left, ⊤) ⟶ Γ(T.left, P.N e U) :=
    T.left.presheaf.map (homOfLE le_top).op
  have hρ (b : Bool) (e : Fin D.numNodes) : ρ (D.branch b e) ≫ P.ev b e U = res e := by
    dsimp only [ρ, Pinching.ev]
    rw [Scheme.Hom.appLE_comp_appLE]
    refine (Pinching.Map.appLE_eq_of_eq (D.branchSection_snd T b e) _ (by
      rw [Scheme.Hom.preimage_top]; exact le_top)).trans ?_
    simp [Scheme.Hom.appLE, res]
  let f (i : Fin D.numComponents) : Γ(P.C i, P.π i ⁻¹ᵁ U) :=
    1 + ∑ j, F.componentApp i V (a j i) * (ρ i ((w j).val) - 1)
  have hf (b : Bool) (e : Fin D.numNodes) :
      P.ev b e U (f _) = 1 + ∑ j, (if (b, e) = (true, j) then 1 else 0) * (res e (w j).val - 1) := by
    dsimp only [f]
    simp only [map_add, map_one, map_sum, map_mul, map_sub, ha', ← CommRingCat.comp_apply, hρ]
  refine ⟨f, fun e ↦ ?_, fun e ↦ ?_⟩
  · change P.ev false e U (f _) = 1
    rw [hf]
    simp
  · change P.ev true e U (f _) = P.tw (P.unitValues w) e U
    rw [hf, Finset.sum_eq_single e]
    · change 1 + _ = res e (w e).val
      simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- The twisted module admits a section with unit components near every point. -/
theorem hasLocalUnits [IsSeparated p] (w : Fin D.numNodes → Γ(T.left, ⊤)ˣ) :
    (D.pinching T).HasLocalUnits ((D.pinching T).unitValues w) := by
  classical
  let Y := pullback p T.hom
  let P := D.pinching T
  intro y
  by_cases h : ∃ (e : Fin D.numNodes) (t : T.left), P.τ e t = y
  · obtain ⟨e, t, rfl⟩ := h
    obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
      (show pullback.fst p T.hom (P.τ e t) ∈ (⊤ : X.Opens) from trivial)
    let U := (pullback.fst p T.hom) ⁻¹ᵁ V
    obtain ⟨a, ha₀, ha₁⟩ := D.exists_lifts_of_units T hV w
    obtain ⟨a', ha'₀, ha'₁⟩ := D.exists_lifts_of_units T hV (w⁻¹)
    obtain ⟨f, hf⟩ := (D.isPinching T U).exists_app_eq (fun i ↦ a i * a' i) (by
      intro j
      rw [map_mul, map_mul, ha₀, ha'₀, ha₁, ha'₁]
      simp only [Pinching.tw, Pinching.unitValues, Pi.inv_apply, ← map_mul, Units.mul_inv, map_one,
        one_mul])
    have he : (P.τ e).app U f = 1 := by
      rw [← P.ev_app false e, hf, map_mul, ha₀, ha'₀, one_mul]
    let W := Y.basicOpen f
    have hW : W ≤ U := Y.basicOpen_le f
    have hy : P.τ e t ∈ W := by
      change t ∈ P.τ e ⁻¹ᵁ Y.basicOpen f
      rw [(P.τ e).preimage_basicOpen, he, Scheme.basicOpen_one]
      exact hyV
    let s : Γ(P.K (P.unitValues w), U) := ⟨a, fun j ↦ by
      rw [ha₀, mul_one, ha₁]⟩
    refine ⟨W, hy, (P.K (P.unitValues w)).presheaf.map (homOfLE hW).op s, fun i ↦ ?_⟩
    have hu := (Y.toRingedSpace.isUnit_res_basicOpen f).map ((P.π i).app W).hom
    have hr : (P.π i).app W (Y.presheaf.map (homOfLE hW).op f) =
        (P.C i).presheaf.map (homOfLE ((P.π i).preimage_mono hW)).op ((P.π i).app U f) :=
      congr($((P.π i).naturality (homOfLE hW).op) f)
    change IsUnit ((P.π i).app W (Y.presheaf.map (homOfLE hW).op f)) at hu
    rw [hr, hf, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  · let U : Y.Opens := ⟨(⋃ e, Set.range (P.τ e))ᶜ, (isClosed_iUnion_of_finite fun e ↦ by
      have : IsClosedImmersion (P.τ e ≫ pullback.snd p T.hom) := by
        rw [D.pinching_τ_snd]
        infer_instance
      let : IsClosedImmersion (P.τ e) := IsClosedImmersion.of_comp _ (pullback.snd p T.hom)
      exact (P.τ e).isClosedEmbedding.isClosed_range).isOpen_compl⟩
    have hN (e : Fin D.numNodes) : P.N e U = ⊥ := bot_unique fun t ht ↦
      (ht (Set.mem_iUnion.mpr ⟨e, ⟨t, rfl⟩⟩)).elim
    refine ⟨U, fun hy ↦ ?_, ⟨fun _ ↦ 1, fun e ↦ ?_⟩, fun _ ↦ isUnit_one⟩
    · obtain ⟨e, t, ht⟩ := Set.mem_iUnion.mp hy
      exact h ⟨e, t, ht⟩
    · have : Subsingleton Γ(T.left, P.N e U) := hN e ▸ inferInstance
      exact Subsingleton.elim _ _

end Langlands.AbelianScheme.NodalNormalization
