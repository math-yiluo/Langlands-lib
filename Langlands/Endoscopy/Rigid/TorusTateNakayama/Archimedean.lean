import Langlands.Endoscopy.Rigid.TorusTateNakayama.Explicit
import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle
import Langlands.ClassFieldTheory.Local.RelativeH1Proof
import Langlands.GaloisCohomology.Global.BrauerSequence.QuadraticComplexSplitting

/-! # The Tate–Nakayama isomorphism of a torus over `ℝ` or `ℂ` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology.Local Tate groupCohomology
open Representation Multiplicative LocalDuality

section TopSubgroup

variable {k G : Type u} [CommRing k] [Group G]

/-- Restriction of group cohomology to the subgroup `⊤` is bijective. -/
theorem groupCohomology_map_top_bijective (A : Rep.{u} k G) (n : ℕ) :
    Function.Bijective (groupCohomology.map (⊤ : Subgroup G).subtype
      (𝟙 (Rep.res (⊤ : Subgroup G).subtype A)) n).hom := by
  let I := groupCohomology.mapIso (B := A) (A := Rep.res (⊤ : Subgroup G).subtype A)
    Subgroup.topEquiv.symm (LinearEquiv.refl k A.V) (fun _ => LinearMap.ext fun _ => rfl) n
  have h : groupCohomology.map (⊤ : Subgroup G).subtype
      (𝟙 (Rep.res (⊤ : Subgroup G).subtype A)) n = I.hom :=
    groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl n
  rw [h]
  exact I.toLinearEquiv.bijective

end TopSubgroup

section TateClass

variable {G : Type u} [Group G] [Fintype G]

/-- For a group of order at most two, a class `a ∈ H²(G, A)` with `H¹(G, A) = 0` which, when
`|G| = 2`, has order two and generates `H²(G, A)`, has the class formation properties on every
subgroup. -/
theorem isTateClass_of_card_le_two (A : Rep.{u} IntegralScalar.{u} G) (a : groupCohomology A 2)
    (hG : Nat.card G ≤ 2) (h1 : Limits.IsZero (groupCohomology A 1))
    (h2 : Nat.card G = 2 → addOrderOf a = 2 ∧ ∀ y, ∃ m : ℤ, y = m • a) :
    IsTateClass A a := by
  intro S
  by_cases hS : Nat.card S ≤ 1
  · have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp hS
    have hsub : Subsingleton (groupCohomology (Rep.res S.subtype A) 2) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_groupCohomology_succ_of_subsingleton _ 1)
    have hS1 : Nat.card S = 1 := le_antisymm hS Nat.card_pos
    refine ⟨isZero_groupCohomology_succ_of_subsingleton _ 0, ?_,
      fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    rw [Subsingleton.elim ((groupCohomology.map S.subtype (𝟙 _) 2).hom a) 0, addOrderOf_zero, hS1]
  · have hSG : Nat.card S ≤ Nat.card G :=
      (Subgroup.card_le_of_le le_top).trans Subgroup.card_top.le
    have hG2 : Nat.card G = 2 := by omega
    have htop : S = ⊤ := Subgroup.card_eq_iff_eq_top S |>.mp (by omega)
    subst htop
    obtain ⟨hord, hgen⟩ := h2 hG2
    have hb1 := groupCohomology_map_top_bijective A 1
    have hb2 := groupCohomology_map_top_bijective A 2
    refine ⟨?_, ?_, fun y => ?_⟩
    · have : Subsingleton (groupCohomology A 1) := ModuleCat.isZero_iff_subsingleton.mp h1
      exact ModuleCat.isZero_iff_subsingleton.mpr hb1.2.subsingleton
    · refine (addOrderOf_injective
        (groupCohomology.map (⊤ : Subgroup G).subtype (𝟙 _) 2).hom.toAddMonoidHom hb2.1 a).trans ?_
      rw [hord, Subgroup.card_top, hG2]
    · obtain ⟨x, rfl⟩ := hb2.2 y
      obtain ⟨m, rfl⟩ := hgen x
      exact ⟨m, map_zsmul _ m a⟩

end TateClass

section Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

set_option maxHeartbeats 1000000 in
/-- For a level `i` whose subgroup fixes `X_*(T)` and a class `α ∈ H²(Gal(E/F), E^×)` with the
class formation properties, the finite Tate–Nakayama isomorphism of `α` gives an isomorphism
`H¹(F, T) ≃ (X_*(T)_Γ)_tor` whose inverse sends the class of `λ` to the class of `c ∪ λ` for every
`c` whose finite cocycle represents `α`. When `Gal(E/F)` is trivial both sides are trivial. -/
theorem Level.exists_torusClassEquiv (i : Level F K)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K T, torusAction F K T σ m = m)
    [Fintype (i.field ≃ₐ[F] i.field)] (α : groupCohomology (unitsRepresentation F i.field) 2)
    (hα : IsTateClass (unitsRepresentation F i.field) α) :
    ∃ d : TorusH1 F K T ≃* TorusClasses F K T,
      (Subsingleton (i.field ≃ₐ[F] i.field) →
        Subsingleton (TorsionCoinvariants (torusAction F K T))) ∧
      ∀ (c : i.Quot → i.Quot → Kˣ)
        (hc : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
          ∀ a b, Units.map (σ : K →* K) (c a b) = c a b)
        (h2 : IsTwoCocycle (fun σ τ : K ≃ₐ[F] K => c σ τ)),
        H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc h2) = α →
        ∀ (ξ : TorsionCoinvariants (torusAction F K T)) (lam : Ylat F K T),
          Coinvariants.mk (torusAction F K T) lam = ξ.val →
          ∃ (zc : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
            (hz : IsLocallyConstant zc.val),
            zc.val = tateNakayamaCochain i c lam ∧ d.symm (ofAdd ξ) = lcClass zc hz := by
  classical
  have hE := i.isSplitTorus_field T hT hY
  let A := unitsRepresentation F i.field
  let D := latticeRepresentation F i.field T
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F i.field T hE
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F i.field T hE
  obtain ⟨-, e, he, -⟩ := finiteTensor freeTensorCup normZeroCocycle (i.field ≃ₐ[F] i.field)
    A D α hα
  obtain ⟨s, hs, -⟩ := torusSplitting F i.field K T hT hE
  let f := AddEquiv.ofBijective (cocharacterLattice.towerExtension F i.field K T)
    (cocharacterLattice.towerExtension_bijective F i.field K T hE)
  obtain ⟨q, hqv, -⟩ := exists_torsionTransport (integralAction D) (torusAction F K T)
    (AlgEquiv.restrictNormalHom i.field) (AlgEquiv.restrictNormalHom_surjective K) f
    (fun σ => cocharacterLattice.towerExtension_galois F i.field K T hE (σ.restrictNormal i.field) σ
      (fun x => (σ.restrictNormal_commutes i.field x).symm))
  refine ⟨s.symm.trans (AddEquiv.toMultiplicative (e.symm.trans q)), fun hG => ?_,
    fun c hc h2 hca ξ lam hlam => ?_⟩
  · have : Subsingleton (H1 (A ⊗ D)) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_groupCohomology_succ_of_subsingleton (A ⊗ D) 0)
    exact (e.symm.trans q).surjective.subsingleton
  · have hq' : Coinvariants.mk (torusAction F K T) lam = (q (q.symm ξ)).val := by
      rw [q.apply_symm_apply]
      exact hlam
    have hx := hqv (q.symm ξ) lam hq'
    obtain ⟨-, z, hz0, hz⟩ := he _ hca (q.symm ξ) (f.symm lam) hx.symm
    obtain ⟨zc, hzc, hzv, hze⟩ := hs z
    refine ⟨zc, hzc, funext fun σ => ?_, ?_⟩
    · rw [hzv σ]
      have h1 : z (σ.restrictNormal i.field) =
          normZeroCochain A D (i.finiteCocycle c hc h2) (f.symm lam)
            (σ.restrictNormal i.field) := congrFun hz0 _
      rw [h1]
      exact (Level.relativeExtend_normZeroCochain i c hc h2 T hE (f.symm lam) σ).trans
        (congrArg (fun m => tateNakayamaCochain i c m σ) (f.apply_symm_apply lam))
    · change s (ofAdd (e (q.symm ξ))) = _
      exact (congrArg (fun w => s (ofAdd w)) hz).symm.trans hze

end Generic

section Archimedean

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

open GaloisCohomology ProfiniteCohomology Langlands.BrauerComparison ArchimedeanGalois

/-- The finite classes of two fundamental cocycles of the same level agree: their inflations have
the same invariant, and inflation and a local invariant are injective. -/
theorem Level.finiteCocycle_class_eq {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (i : Level F K) {c c' : i.Quot → i.Quot → Kˣ}
    (hc : IsFundamentalCocycle inv i c) (hc' : IsFundamentalCocycle inv i c') :
    H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc.1 hc.2.1) =
      H2π (unitsRepresentation F i.field) (i.finiteCocycle c' hc'.1 hc'.2.1) :=
  relativeToContinuous_two_injective F i.field K ((unitsModuleContinuousEquiv F K 2).symm.injective
    (hinv.injective ((i.inv_finiteCocycle inv c hc).trans (i.inv_finiteCocycle inv c' hc').symm)))

/-- For `F ≅ ℝ` or `F ≅ ℂ`, `Gal(K/F)` has at most two elements. -/
theorem card_le_two_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) :
    Nat.card (K ≃ₐ[F] K) ≤ 2 := by
  have := finite_of_archimedean (K := K) hF
  rcases hF with hF | hF
  · obtain ⟨e⟩ := hF
    exact (card_eq_two_of_real e).le
  · obtain ⟨e⟩ := hF
    have : Subsingleton (K ≃ₐ[F] K) :=
      ⟨fun σ τ => (eq_one_of_complex e σ).trans (eq_one_of_complex e τ).symm⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans (by norm_num)

/-- The class of `1/2` in `ℚ/ℤ` is nonzero. -/
theorem rationalClass_half_ne_zero : rationalClass (1 / 2 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mp h
  have h2 : ((2 * k : ℤ) : ℚ) = 1 := by
    push_cast
    rw [hk]
    norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- Over `F ≅ ℝ` or `F ≅ ℂ`, the finite class of a fundamental cocycle of a level has the class
formation properties: `Gal(E/F)` has order at most two, `H¹(Gal(E/F), E^×) = 0` (Hilbert 90),
and for `[E : F] = 2` the class has invariant `1/2`, so it has order two, and every class has
invariant `0` or `1/2`. -/
theorem Level.isTateClass_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (hhalf : ∀ y, y ≠ 0 → inv y = rationalClass (1 / 2)) (i : Level F K)
    (c : i.Quot → i.Quot → Kˣ) (hc : IsFundamentalCocycle inv i c)
    [Fintype (i.field ≃ₐ[F] i.field)] :
    IsTateClass (unitsRepresentation F i.field)
      (H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc.1 hc.2.1)) := by
  set α := H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc.1 hc.2.1)
  let J : groupCohomology (unitsRepresentation F i.field) 2 → RationalModIntegers :=
    fun x => inv ((unitsModuleContinuousEquiv F K 2).symm (relativeToContinuous F i.field K 2 x))
  have hJinj : Function.Injective J := fun x y h =>
    relativeToContinuous_two_injective F i.field K
      ((unitsModuleContinuousEquiv F K 2).symm.injective (hinv.injective h))
  have hJadd : ∀ x y, J (x + y) = J x + J y := fun x y => by
    simp only [J, map_add]
    exact hinv.map_add _ _
  have hJ0 : J 0 = 0 := by
    simp only [J, map_zero]
    exact hinv.map_zero
  have hJα : J α = rationalClass (1 / (Module.finrank F i.field : ℚ)) :=
    i.inv_finiteCocycle inv c hc
  have hJval : ∀ x, J x = 0 ∨ J x = rationalClass (1 / 2) := fun x => by
    by_cases h : (unitsModuleContinuousEquiv F K 2).symm (relativeToContinuous F i.field K 2 x) = 0
    · left
      simp only [J, h]
      exact hinv.map_zero
    · right
      exact hhalf _ h
  have := finite_of_archimedean (K := K) hF
  have hcard : Nat.card (i.field ≃ₐ[F] i.field) ≤ 2 := by
    rw [← Nat.card_congr i.quotEquiv.toEquiv]
    exact (Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective).trans
      (card_le_two_of_archimedean hF)
  refine isTateClass_of_card_le_two _ α hcard ?_ fun h2 => ?_
  · exact ModuleCat.isZero_iff_subsingleton.mpr (finiteRelativeH1Vanishing F i.field)
  · have hfin : (Module.finrank F i.field : ℚ) = 2 := by
      rw [← IsGalois.card_aut_eq_finrank, h2]
      norm_num
    rw [hfin] at hJα
    have hα0 : α ≠ 0 := fun h => by
      rw [h, hJ0] at hJα
      exact rationalClass_half_ne_zero hJα.symm
    have h2α : 2 • α = 0 := hJinj (by
      rw [two_nsmul, hJadd, hJα, hJ0, ClassFieldTheory.Global.Reciprocity.rationalClass_half_add_half])
    refine ⟨addOrderOf_eq_prime h2α hα0, fun y => ?_⟩
    rcases hJval y with h | h
    · exact ⟨0, by rw [zero_smul]; exact hJinj (h.trans hJ0.symm)⟩
    · exact ⟨1, by rw [one_smul]; exact hJinj (h.trans hJα.symm)⟩

/-- The trivial subgroup of `Gal(K/F)` for `F ≅ ℝ` or `F ≅ ℂ`, open since `Gal(K/F)` is
finite. -/
def botOpenNormalSubgroup (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) :
    OpenNormalSubgroup (K ≃ₐ[F] K) where
  toSubgroup := ⊥
  isOpen' := by
    have := discreteTopology_of_archimedean (K := K) hF
    exact isOpen_discrete _

/-- The level `(K/F, 1)` for `F ≅ ℝ` or `F ≅ ℂ`. -/
def archimedeanLevel (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) : Level F K :=
  ⟨botOpenNormalSubgroup hF, 1⟩

/-- **Tate–Nakayama for tori over `ℝ` and `ℂ`** in Kaletha's explicit form: for a local invariant
whose nonzero values are `1/2`, there is an isomorphism `H¹(F, T) ≃ (X_*(T)_Γ)_tor` whose inverse
sends the class of `λ` to the class of the Tate–Nakayama cochain `c ∪ λ`, for every level whose
subgroup fixes `X_*(T)` and every fundamental cocycle `c` of the level. -/
theorem exists_tateNakayama_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (hhalf : ∀ y, y ≠ 0 → inv y = rationalClass (1 / 2))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    ∃ d : TorusH1 F K T ≃* TorusClasses F K T, ∀ (i : Level F K) (c : i.Quot → i.Quot → Kˣ),
      IsFundamentalCocycle inv i c →
      (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
        ∀ m : Ylat F K T, torusAction F K T σ m = m) →
      ∀ (ξ : TorsionCoinvariants (torusAction F K T)) (lam : Ylat F K T),
        Coinvariants.mk (torusAction F K T) lam = ξ.val →
        ∃ (zc : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
          (hz : IsLocallyConstant zc.val),
          zc.val = tateNakayamaCochain i c lam ∧ d.symm (ofAdd ξ) = lcClass zc hz := by
  classical
  let i₀ : Level F K := archimedeanLevel hF
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalCocycle hinv i₀
  have hY₀ : ∀ σ : K ≃ₐ[F] K, σ ∈ (i₀.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K T, torusAction F K T σ m = m := by
    intro σ hσ m
    rw [Subgroup.mem_bot.mp hσ, map_one]
    rfl
  let _ : Fintype (i₀.field ≃ₐ[F] i₀.field) := Fintype.ofFinite _
  obtain ⟨d, -, hd⟩ := i₀.exists_torusClassEquiv T hT hY₀ _
    (i₀.isTateClass_of_archimedean hF hinv hhalf c₀ hc₀)
  refine ⟨d, ?_⟩
  rintro ⟨N, n⟩ c hc hY ξ lam hlam
  by_cases hN : (N : Subgroup (K ≃ₐ[F] K)) = ⊥
  · obtain rfl : N = botOpenNormalSubgroup hF :=
      OpenNormalSubgroup.toSubgroup_injective (a₁ := N) (a₂ := botOpenNormalSubgroup hF) hN
    exact hd c hc.1 hc.2.1 (i₀.finiteCocycle_class_eq hinv hc hc₀) ξ lam hlam
  · have hex : ∃ τ ∈ (N : Subgroup (K ≃ₐ[F] K)), τ ≠ 1 := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hN ((Subgroup.eq_bot_iff_forall _).mpr h)
    obtain ⟨τ, hτN, hτ1⟩ := hex
    have htop : ∀ σ : K ≃ₐ[F] K, σ ∈ (N : Subgroup (K ≃ₐ[F] K)) := by
      rcases hF with hF | hF
      · obtain ⟨e⟩ := hF
        have hτ : τ = conj e := (eq_one_or_eq_conj e τ).resolve_left hτ1
        intro σ
        rcases eq_one_or_eq_conj e σ with rfl | rfl
        · exact one_mem _
        · exact hτ ▸ hτN
      · obtain ⟨e⟩ := hF
        exact absurd (eq_one_of_complex e τ) hτ1
    let i : Level F K := ⟨N, n⟩
    have hquot : Subsingleton i.Quot := ⟨fun x y => by
      induction x using QuotientGroup.induction_on
      induction y using QuotientGroup.induction_on
      exact QuotientGroup.eq.mpr (htop _)⟩
    have hgal : Subsingleton (i.field ≃ₐ[F] i.field) := i.quotEquiv.symm.injective.subsingleton
    let _ : Fintype (i.field ≃ₐ[F] i.field) := Fintype.ofFinite _
    obtain ⟨d', hsub, hd'⟩ := i.exists_torusClassEquiv T hT hY _
      (i.isTateClass_of_archimedean hF hinv hhalf c hc)
    have := hsub hgal
    obtain ⟨zc, hz, hzv, hze⟩ := hd' c hc.1 hc.2.1 rfl ξ lam hlam
    refine ⟨zc, hz, hzv, ?_⟩
    rw [← hze]
    obtain rfl : ξ = 0 := Subsingleton.elim _ _
    rw [ofAdd_zero, map_one, map_one]

end Archimedean

end Langlands.Endoscopy.Rigid
