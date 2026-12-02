import Langlands.AbelianScheme.CurveAbelDifferenceSmoothStatement
import Langlands.AbelianScheme.CurveAbelDifferenceQuotientStatement
import WeilConjectures.AlgebraicGeometry.Hilbert.CurvePower
import WeilConjectures.AlgebraicGeometry.Curve.DivisorIdealSheaf

/-! # The Abel difference map is a quotient map once it is smooth and surjective -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

namespace CurveAbelDifferenceQuotient

section IdealClass

variable {X : Scheme.{u}}

/-- The class in `Pic X` of the dual `I^∨` of an invertible ideal sheaf `I` is the line bundle
`𝒪_X(D)` of the effective Cartier divisor `D` cut out by `I`. -/
def idealDualClass (I : X.IdealSheafData) (hI : I.IsInvertible) : X.Pic :=
  haveI := hI.isInvertible_dual_toModules
  Scheme.Pic.ofIsInvertible I.toModulesᵛ

theorem idealDualClass_congr {I J : X.IdealSheafData} (h : I = J) (hI : I.IsInvertible)
    (hJ : J.IsInvertible) : idealDualClass I hI = idealDualClass J hJ := by
  subst h
  rfl

/-- The class of the dual of a product of invertible ideal sheaves is the product of the classes,
expressing `𝒪(D + D') = 𝒪(D) ⊗ 𝒪(D')`. -/
theorem idealDualClass_mul {I J : X.IdealSheafData} (hI : I.IsInvertible)
    (hJ : J.IsInvertible) :
    idealDualClass (I * J) (hI.mul hJ) = idealDualClass I hI * idealDualClass J hJ := by
  have := hI.isInvertible_toModules
  have := hJ.isInvertible_toModules
  have := (hI.mul hJ).isInvertible_toModules
  obtain ⟨e⟩ := hI.nonempty_toModules_iso_dual_tensorObj_mul hJ
  have h := Scheme.Pic.ofIsInvertible_eq_of_iso e
  rw [Scheme.Pic.ofIsInvertible_tensorObj, Scheme.Pic.ofIsInvertible_dual] at h
  simp only [idealDualClass, Scheme.Pic.ofIsInvertible_dual]
  rw [h, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]

variable (X) in
/-- The submonoid of invertible ideal sheaves of `X` (the effective Cartier divisors). -/
def invertibleIdeals : Submonoid X.IdealSheafData where
  carrier := {I | I.IsInvertible}
  mul_mem' hI hJ := Scheme.IdealSheafData.IsInvertible.mul hI hJ
  one_mem' := Scheme.IdealSheafData.isInvertible_top

variable (X) in
/-- `D ↦ 𝒪_X(D)` as a monoid homomorphism from effective Cartier divisors to `Pic X`. -/
def idealDualClassHom : invertibleIdeals X →* X.Pic :=
  MonoidHom.mk' (fun I ↦ idealDualClass I.1 I.2) fun I J ↦ idealDualClass_mul I.2 J.2

/-- The class of the dual of a finite product of invertible ideal sheaves is the product of
the classes. -/
theorem idealDualClass_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (hI : ∀ i, (I i).IsInvertible) (h : (∏ i ∈ s, I i).IsInvertible) :
    idealDualClass (∏ i ∈ s, I i) h = ∏ i ∈ s, idealDualClass (I i) (hI i) := by
  have e : ((∏ i ∈ s, (⟨I i, hI i⟩ : invertibleIdeals X) : invertibleIdeals X) :
      X.IdealSheafData) = ∏ i ∈ s, I i :=
    Submonoid.coe_finsetProd (invertibleIdeals X) (fun i ↦ ⟨I i, hI i⟩) s
  rw [idealDualClass_congr e.symm h (∏ i ∈ s, (⟨I i, hI i⟩ : invertibleIdeals X)).2]
  exact map_prod (idealDualClassHom X) _ s

end IdealClass

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- For a split divisor `D = Σᵢ [xᵢ]` with ideal sheaf the product of the ideals of the graphs
of the `xᵢ`, the equality `𝒪(D) = ⊗ᵢ 𝒪(Γ_{xᵢ})` holds in `Pic (C ×_k T)`. -/
theorem abelClass_eq_prod [SmoothOfRelativeDimension 1 c] [IsProper c] {d : ℕ}
    {T : Over (Spec (.of k))} (D : (hilbertPresheaf c d).obj (.op T))
    (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom)
    (hD : D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1) :
    abelClass c D = ∏ i, abelClass c (curveGraphDivisor c (x i) (hx i)) := by
  change idealDualClass D.1 D.2.isInvertible =
    ∏ i, idealDualClass (curveGraphDivisor c (x i) (hx i)).1
      (curveGraphDivisor c (x i) (hx i)).2.isInvertible
  exact (idealDualClass_congr hD D.2.isInvertible (hD ▸ D.2.isInvertible)).trans
    (idealDualClass_prod _ _ (fun i ↦ (curveGraphDivisor c (x i) (hx i)).2.isInvertible) _)

/-- The divisor `Σᵢ Γ_{pᵢ}` of a `T`-point `p = (p₁, …, p_d)` of the fibre power `C^d` is the
split divisor of the `T`-points `pᵢ` of `C`. -/
theorem exists_fiberPowerGraphSum_eq_prod [IsSeparated c] {T : Over (Spec (.of k))} :
    ∀ {d : ℕ} (p : T ⟶ fiberPower c d), ∃ (x : Fin d → (T.left ⟶ C))
      (hx : ∀ i, x i ≫ c = T.hom), fiberPowerGraphSum c p = ∏ i, (curveGraphDivisor c (x i) (hx i)).1
  | 0, _ => ⟨Fin.elim0, fun i ↦ i.elim0, (Fin.prod_univ_zero _).symm⟩
  | d + 1, p => by
    obtain ⟨x, hx, h⟩ := exists_fiberPowerGraphSum_eq_prod (p ≫ fiberPowerFst c d)
    have ha : (p.left ≫ fiberPowerSnd c d) ≫ c = T.hom := by
      rw [Category.assoc, fiberPowerSnd_comp]
      exact Over.w p
    have hG : ∀ (a b : T.left ⟶ C) (ha : a ≫ c = T.hom) (hb : b ≫ c = T.hom), a = b →
        (curveGraphDivisor c a ha).1 = (curveGraphDivisor c b hb).1 := by
      rintro a b ha hb rfl
      rfl
    let x' : Fin (d + 1) → (T.left ⟶ C) :=
      Fin.snoc (α := fun _ ↦ T.left ⟶ C) x (p.left ≫ fiberPowerSnd c d)
    have hx' : ∀ i, x' i ≫ c = T.hom := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [x', Fin.snoc_last]
        exact ha
      · simp only [x', Fin.snoc_castSucc]
        exact hx j
    refine ⟨x', hx', ?_⟩
    rw [Fin.prod_univ_castSucc]
    change fiberPowerGraphSum c (p ≫ fiberPowerFst c d) * _ = _
    rw [h]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ hG _ _ _ _ (Fin.snoc_castSucc (α := fun _ ↦ T.left ⟶ C) _ _ _).symm
    · exact hG _ _ ha _ (Fin.snoc_last (α := fun _ ↦ T.left ⟶ C) _ _).symm

/-- Over an algebraically closed field `K`, every `K`-point of `Hilb^d_{C/k}` is a split divisor
`Σᵢ [xᵢ]` of `K`-points `xᵢ` of `C`. It lifts along the finite surjective iterated addition
morphism `C^d ⟶ Hilb^d_{C/k}` because a nonempty finite `K`-scheme has a `K`-point. -/
theorem exists_eq_prod_of_isAlgClosed [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] {d : ℕ} {H : Over (Spec (.of k))}
    (e : (hilbertPresheaf c d).RepresentableBy H) (K : Type u) [Field K] [Algebra k K]
    [IsAlgClosed K] {T : Over (Spec (.of k))}
    (hT : T = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (v : T ⟶ H) :
    ∃ (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom),
      (e.homEquiv v).1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 := by
  subst hT
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  obtain ⟨π, hfin, -, -, hsurj, -, hπ⟩ := exists_iteratedAddition_hilbertPresheaf_curve c d H e
  let vl : Spec (.of K) ⟶ H.left := v.left
  let q : Limits.pullback (C := Scheme.{u}) π.left vl ⟶ Spec (.of K) := Limits.pullback.snd π.left vl
  have : IsFinite q := by
    have := hfin
    exact inferInstanceAs (IsFinite (Limits.pullback.snd π.left vl))
  have : Surjective q := by
    have := hsurj
    exact inferInstanceAs (Surjective (Limits.pullback.snd π.left vl))
  have : LocallyOfFiniteType q := inferInstance
  obtain ⟨t₀⟩ : Nonempty (Spec (.of K)) := inferInstance
  obtain ⟨z, -⟩ := q.surjective t₀
  have : JacobsonSpace (Limits.pullback (C := Scheme.{u}) π.left vl) :=
    LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨y, -, hy'⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨z, trivial⟩
    isClosed_univ.isLocallyClosed
  have hy : IsClosed {y} := hy'
  have hs : pointOfClosedPoint q y hy ≫ q = 𝟙 _ := pointOfClosedPoint_comp q y hy
  let w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ fiberPower c d :=
    Over.homMk (pointOfClosedPoint q y hy ≫ Limits.pullback.fst π.left vl)
      (by
        rw [Category.assoc, ← Over.w π, Limits.pullback.condition_assoc, ← Category.assoc, hs]
        exact (Category.id_comp _).trans (Over.w v))
  have hw : w ≫ π = v := by
    ext1
    simp only [w, Over.comp_left, Over.homMk_left, Category.assoc, Limits.pullback.condition]
    rw [← Category.assoc, hs]
    exact Category.id_comp _
  obtain ⟨x, hx, hxe⟩ := exists_fiberPowerGraphSum_eq_prod c w
  exact ⟨x, hx, by rw [← hw, hπ, hxe]⟩

/-- The fppf sheafification map of a presheaf on `k`-schemes is injective on sections over
`Spec K` for an algebraically closed field `K`. Two sections with equal images agree on a
member `Z ⟶ Spec K` of an fppf covering with `Z` nonempty, and such a `Z` has a `K`-point. -/
theorem toSheafify_app_injective_of_isAlgClosed (K : Type u) [Field K] [Algebra k K]
    [IsAlgClosed K] (P : (Over (Spec (.of k)))ᵒᵖ ⥤ Type (u + 1))
    (a b : P.obj (.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))))
    (h : (toSheafify (Scheme.fppfTopology.over (Spec (.of k))) P).app _ a =
      (toSheafify (Scheme.fppfTopology.over (Spec (.of k))) P).app _ b) : a = b := by
  let J := Scheme.fppfTopology.over (Spec (.of k))
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  obtain ⟨t₀⟩ : Nonempty T.left := inferInstanceAs (Nonempty (Spec (.of K)))
  obtain ⟨Z, g, hg, -, hlfp, z, -⟩ := Scheme.exists_flat_mem_of_mem_fppfTopology_over
    (Presheaf.equalizerSieve_mem J (toSheafify J P) a b h) t₀
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace g.left
  obtain ⟨x, -, hx'⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨z, trivial⟩
    isClosed_univ.isLocallyClosed
  have hx : IsClosed {x} := hx'
  let τ : T ⟶ Z := Over.homMk (pointOfClosedPoint g.left x hx) (by
    rw [← Over.w g, pointOfClosedPoint_comp_assoc]
    rfl)
  have hτ : τ ≫ g = 𝟙 T := by
    ext1
    exact pointOfClosedPoint_comp g.left x hx
  have h' := Sieve.downward_closed (Presheaf.equalizerSieve (F := P) a b) hg τ
  rw [hτ] at h'
  change P.map (𝟙 T).op a = P.map (𝟙 T).op b at h'
  rw [op_id, P.map_id] at h'
  exact h'

variable [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  {J : Over (Spec (.of k))} (r : (picardFunctorDegree c 0).obj.RepresentableBy J) {d : ℕ}
  {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H)
  {Z : Over (Spec (.of k))}

/-- A morphism `Ψ : H ×_k H ⟶ Z` satisfying the hypothesis of
`CurveAbelDifferenceQuotientStatement` takes equal values at two points of `H ×_k H` with values
in an algebraically closed field `K` that have the same image under the Abel difference map. -/
theorem comp_eq_of_isAlgClosed (Ψ : H ⊗ H ⟶ Z)
    (hΨ : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (T : Over (Spec (.of k))),
      T = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
      ∀ (x y x' y' : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom)
        (hy : ∀ i, y i ≫ c = T.hom) (hx' : ∀ i, x' i ≫ c = T.hom)
        (hy' : ∀ i, y' i ≫ c = T.hom) (D E D' E' : (hilbertPresheaf c d).obj (.op T)),
        D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
        E.1 = ∏ i, (curveGraphDivisor c (y i) (hy i)).1 →
        D'.1 = ∏ i, (curveGraphDivisor c (x' i) (hx' i)).1 →
        E'.1 = ∏ i, (curveGraphDivisor c (y' i) (hy' i)).1 →
        (∏ i, abelClass c (curveGraphDivisor c (x i) (hx i))) *
            (∏ i, abelClass c (curveGraphDivisor c (y i) (hy i)))⁻¹ =
          (∏ i, abelClass c (curveGraphDivisor c (x' i) (hx' i))) *
            (∏ i, abelClass c (curveGraphDivisor c (y' i) (hy' i)))⁻¹ →
        lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ =
          lift (e.homEquiv.symm D') (e.homEquiv.symm E') ≫ Ψ)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (u₁ u₂ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ H ⊗ H)
    (h : u₁ ≫ curveAbelDifferenceMap c r e = u₂ ≫ curveAbelDifferenceMap c r e) :
    u₁ ≫ Ψ = u₂ ≫ Ψ := by
  have hu (u : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ H ⊗ H) :
      u = lift (e.homEquiv.symm (e.homEquiv (u ≫ fst H H)))
        (e.homEquiv.symm (e.homEquiv (u ≫ snd H H))) := by
    simp only [Equiv.symm_apply_apply]
    exact (lift_comp_fst_snd u).symm
  obtain ⟨x₁, hx₁, hD₁⟩ := exists_eq_prod_of_isAlgClosed c e K rfl (u₁ ≫ fst H H)
  obtain ⟨y₁, hy₁, hE₁⟩ := exists_eq_prod_of_isAlgClosed c e K rfl (u₁ ≫ snd H H)
  obtain ⟨x₂, hx₂, hD₂⟩ := exists_eq_prod_of_isAlgClosed c e K rfl (u₂ ≫ fst H H)
  obtain ⟨y₂, hy₂, hE₂⟩ := exists_eq_prod_of_isAlgClosed c e K rfl (u₂ ≫ snd H H)
  rw [hu u₁, hu u₂, lift_comp_curveAbelDifferenceMap, lift_comp_curveAbelDifferenceMap] at h
  have h' := toSheafify_app_injective_of_isAlgClosed K _ _ _ (r.homEquiv.symm.injective h)
  rw [hu u₁, hu u₂]
  refine hΨ K _ rfl x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ _ _ _ _ hD₁ hE₁ hD₂ hE₂ ?_
  rw [← abelClass_eq_prod c _ x₁ hx₁ hD₁, ← abelClass_eq_prod c _ y₁ hy₁ hE₁,
    ← abelClass_eq_prod c _ x₂ hx₂ hD₂, ← abelClass_eq_prod c _ y₂ hy₂ hE₂]
  exact congrArg Subtype.val h'

end CurveAbelDifferenceQuotient

/-- If the Abel difference map is smooth and surjective in large degree, it satisfies the
factorization property in `CurveAbelDifferenceQuotientStatement` in the same range. -/
def CurveAbelDifferenceQuotientReductionStatement : Prop :=
  CurveAbelDifferenceSmoothStatement.{u} → CurveAbelDifferenceQuotientStatement.{u}

open CurveAbelDifferenceQuotient in
/-- **The Abel difference map is a quotient map once it is smooth and surjective.**
`CurveAbelDifferenceSmoothStatement` implies `CurveAbelDifferenceQuotientStatement`, with the
same `d₀`. For `d ≥ d₀` the Abel difference map `α : H ×_k H ⟶ J` is smooth and surjective,
hence an effective epimorphism of schemes. A morphism `Ψ : H ×_k H ⟶ Z` descends along `α` once
its two pullbacks to `R = (H ×_k H) ×_J (H ×_k H)` agree. The scheme `R` is smooth over `k`, hence
reduced, and `Z` is separated over `k`. Thus agreement at the points of `R` with values in
algebraic closures of its residue fields, given by `comp_eq_of_isAlgClosed`, suffices. -/
theorem curveAbelDifferenceQuotientReduction :
    CurveAbelDifferenceQuotientReductionStatement.{u} := by
  intro hS k _ C c _ _ _ J r
  obtain ⟨d₀, hd₀⟩ := hS k C c J r
  refine ⟨d₀, fun d hd H e Z hZ Ψ hΨ ↦ ?_⟩
  obtain ⟨hsm, hsurj⟩ := hd₀ d hd H e
  let α := curveAbelDifferenceMap c r e
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  have : SmoothOfRelativeDimension d H.hom :=
    smoothOfRelativeDimension_of_representableBy_hilbertPresheaf c
      (isRepresentable_hilbertPresheaf_curve c) d H e
  have : Smooth H.hom := SmoothOfRelativeDimension.smooth d H.hom
  have : IsSeparated Z.hom := hZ
  have : Smooth α.left := hsm
  have : Surjective α.left := hsurj
  have : Flat α.left := inferInstance
  -- the two pullbacks of `Ψ` to `R = (H ×_k H) ×_J (H ×_k H)` agree
  have hZ' : pullback.fst α.left α.left ≫ Ψ.left ≫ Z.hom =
      pullback.snd α.left α.left ≫ Ψ.left ≫ Z.hom := by
    rw [Over.w Ψ, ← Over.w α, pullback.condition_assoc]
  have hR : pullback.fst α.left α.left ≫ Ψ.left = pullback.snd α.left α.left ≫ Ψ.left := by
    have : Smooth (pullback.fst α.left α.left ≫ (H ⊗ H).hom) := by
      change Smooth (pullback.fst α.left α.left ≫ pullback.fst H.hom H.hom ≫ H.hom)
      infer_instance
    have : IsReduced (pullback α.left α.left) :=
      isReduced_of_smooth (pullback.fst α.left α.left ≫ (H ⊗ H).hom)
    refine ext_of_fromSpecResidueField_eq _ _ Z.hom Set.univ dense_univ (fun p _ ↦ ?_)
      (by simpa only [Category.assoc] using hZ')
    let R := pullback α.left α.left
    let κ := R.residueField p
    let φ : CommRingCat.of k ⟶ κ :=
      Spec.preimage (R.fromSpecResidueField p ≫ pullback.fst α.left α.left ≫ (H ⊗ H).hom)
    let K := AlgebraicClosure κ
    let : Algebra k K := ((algebraMap κ K).comp φ.hom).toAlgebra
    have hK : Spec.map (CommRingCat.ofHom (algebraMap k K)) =
        Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ R.fromSpecResidueField p ≫
          pullback.fst α.left α.left ≫ (H ⊗ H).hom := by
      rw [← Spec.map_preimage (R.fromSpecResidueField p ≫ pullback.fst α.left α.left ≫
        (H ⊗ H).hom), ← Spec.map_comp]
      rfl
    let s := Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ R.fromSpecResidueField p
    let u₁ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ H ⊗ H :=
      Over.homMk (s ≫ pullback.fst α.left α.left) (by
        simp only [s, Category.assoc]
        exact hK.symm)
    let u₂ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ H ⊗ H :=
      Over.homMk (s ≫ pullback.snd α.left α.left) (by
        rw [Category.assoc, ← Over.w α, ← pullback.condition_assoc, Over.w α]
        simp only [s, Category.assoc]
        exact hK.symm)
    have h₁₂ : u₁ ≫ α = u₂ ≫ α := by
      ext1
      simp only [u₁, u₂, Over.comp_left, Over.homMk_left, Category.assoc, pullback.condition]
    have hG := congrArg CommaMorphism.left (comp_eq_of_isAlgClosed c r e Ψ hΨ K u₁ u₂ h₁₂)
    simp only [u₁, u₂, Over.comp_left, Over.homMk_left] at hG
    obtain ⟨pt⟩ : Nonempty (Spec (.of K)) := inferInstance
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ K))) :=
      ⟨fun _ ↦ ⟨pt, Subsingleton.elim _ _⟩⟩
    refine ext_of_isDominant_of_isSeparated Z.hom ?_
      (Spec.map (CommRingCat.ofHom (algebraMap κ K))) ?_
    · simp only [Category.assoc, hZ']
    · exact hG
  have hdesc : ∀ {W : Scheme.{u}} (g₁ g₂ : W ⟶ (H ⊗ H).left), g₁ ≫ α.left = g₂ ≫ α.left →
      g₁ ≫ Ψ.left = g₂ ≫ Ψ.left := by
    intro W g₁ g₂ hg
    have := congrArg (pullback.lift g₁ g₂ hg ≫ ·) hR
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using this
  -- the descended morphism `f : J ⟶ Z`
  have hf₀ : α.left ≫ EffectiveEpi.desc α.left Ψ.left hdesc = Ψ.left :=
    EffectiveEpi.fac α.left Ψ.left hdesc
  let f : J ⟶ Z := Over.homMk (EffectiveEpi.desc α.left Ψ.left hdesc) (by
    rw [← cancel_epi α.left, ← Category.assoc, hf₀, Over.w Ψ, Over.w α])
  refine ⟨f, fun T x y hx hy D E hD hE L hL ↦ ?_⟩
  have hL' : L = curveDivisorDifference c D E := Subtype.ext (by
    rw [hL]
    change _ = abelClass c D * (abelClass c E)⁻¹
    rw [abelClass_eq_prod c D x hx hD, abelClass_eq_prod c E y hy hE])
  rw [hL', ← lift_comp_curveAbelDifferenceMap, Category.assoc]
  congr 1
  ext1
  exact hf₀

end Langlands.AbelianScheme
