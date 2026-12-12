import Langlands.Global.AdelicRegularizedPairingIncrement
import Langlands.Global.AdelicNestedSplitHaarCoordinates
import Langlands.Global.AdelicRegularizedConeIntegralExtensionality
import Langlands.Global.AdelicCharacteristicCorootShellIntegral

/-! # Relative face integrals as split integrals of Levi regularized cone integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Function
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace ArthurRelative ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

private local instance leviFaceAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "T" => fam.T
local notation "D" => fam.coroots
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "R" => fam.relativeSimpleRoots I
local notation "A" => fam.relativeSimpleRoots Q
set_option quotPrecheck false in
local notation "B" => (low).relativeSimpleRoots L
local notation "w" => weight fam.connectedReductive fam.maximalSplit fam.ν D Δ
local notation "π" => levelProjection fam.connectedReductive fam.maximalSplit fam.ν D

omit [NumberField F] in
private theorem negOrthant_smul {σ : Type*} [Fintype σ] (a : σ → ℂ) (b : ℂ)
    (q : MvPolynomial σ ℂ) :
    negativeOrthantRegularizedIntegral a (b • q) = b * negativeOrthantRegularizedIntegral a q := by
  by_cases h : b = 0
  · simp [h, negativeOrthantRegularizedIntegral]
  simp only [negativeOrthantRegularizedIntegral, MvPolynomial.support_smul_eq h,
    MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [NumberField F] in
private theorem negOrthant_reindex {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : τ ≃ σ) (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    negativeOrthantRegularizedIntegral (z ∘ e) (MvPolynomial.rename e.symm p) =
      negativeOrthantRegularizedIntegral z p := by
  unfold negativeOrthantRegularizedIntegral
  rw [MvPolynomial.support_rename_of_injective e.symm.injective,
    Finset.sum_image (fun _ _ _ _ h => Finsupp.mapDomain_injective e.symm.injective h)]
  apply Finset.sum_congr rfl
  intro k _
  rw [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
  congr 1
  apply Fintype.prod_equiv e
  intro j
  rw [← e.symm_apply_apply j, Finsupp.mapDomain_apply_of_injective e.symm.injective]
  simp

omit [NumberField F] in
private theorem polynomialShift_zero {σ : Type*} (P : MvPolynomial σ ℂ) :
    polynomialShift (0 : σ → ℝ) P = P := by
  simp [polynomialShift]

omit [NumberField F] in
private theorem eval_polynomialShift {σ : Type*} (b c : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval (fun i => (c i : ℂ)) (polynomialShift b P) =
      MvPolynomial.eval (fun i => ((c i + b i : ℝ) : ℂ)) P := by
  simp only [polynomialShift, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply,
    MvPolynomial.comp_aeval, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self_apply, Complex.ofReal_add]

omit [NumberField F] in
/-- A regularized orthant term with vertex `b` is the term with vertex `0` of the shifted
polynomial, scaled by the exponential at the vertex. -/
private theorem regularizedOrthantTerm_eq_vertex_zero {σ : Type*} [Fintype σ] (b : σ → ℝ)
    (P : MvPolynomial σ ℂ) (z : σ → ℂ) :
    regularizedOrthantTerm b P z =
      regularizedOrthantTerm 0 (Complex.exp (∑ i, (b i : ℂ) * z i) • polynomialShift b P) z := by
  simp only [regularizedOrthantTerm, polynomialShift_zero, negOrthant_smul, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, Complex.exp_zero, one_mul]

omit [NumberField F] in
private theorem mem_relSimple {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (f : StandardParabolicFamily F H) (J : StandardIndex F H f.i f.ν) (α : characterLattice f.T) :
    α ∈ f.relativeSimpleRoots J ↔ α ∈ simpleRelativeRoots f.i f.ν \ J.val := by
  rw [relativeSimpleRoots, Finset.mem_filter, ArthurTruncation.mem_simpleFinset]
  rfl

omit [NumberField F] in
private theorem weightCoordinate_eq {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (f : StandardParabolicFamily F H) (J : StandardIndex F H f.i f.ν) (y : V f.T)
    (α : f.relativeSimpleRoots J) :
    f.weightCoordinate J y α =
      weight f.connectedReductive f.maximalSplit f.ν f.coroots (simpleRelativeRoots f.i f.ν)
        α.val y := by
  have he : (simpleFinset f.ν f.connectedReductive f.maximalSplit : Set (characterLattice f.T)) =
      simpleRelativeRoots f.i f.ν :=
    Set.ext fun _ => mem_simpleFinset _ _
  unfold weightCoordinate
  rw [he]

omit [NumberField F] in
/-- For a Levi subgroup sharing the maximal split torus, an intrinsic fundamental weight of a
Levi simple root is the ambient fundamental weight of the coroot part along the Levi. -/
private theorem nestedWeight_eq {F' : Type} [Field F'] {G' L' : GroupScheme (Spec (CommRingCat.of F'))}
    [IsAffineHom G'.X.hom] [IsAffineHom L'.X.hom]
    {T' : CommGroupScheme (Spec (CommRingCat.of F'))}
    {i' : T'.toGrp ⟶ G'} {iL' : T'.toGrp ⟶ L'}
    [Mono i'.hom.hom.left] [Mono iL'.hom.hom.left]
    (hG : IsConnectedReductive G') (hi : IsMaximalSplitTorus i')
    (hL : IsConnectedReductive L') (hiL : IsMaximalSplitTorus iL') (j : L' ⟶ G')
    {ν : cocharacterLattice T'} (D' : RelativeRootReflectionData i')
    (DL : RelativeRootReflectionData iL') (hc : iL' ≫ j = i')
    (hν : IsGenericCocharacter i' ν) (hνL : IsGenericCocharacter iL' ν)
    {J : Set (characterLattice T')} (hJ : J ⊆ simpleRelativeRoots i' ν)
    (he : simpleRelativeRoots iL' ν = J) {α : characterLattice T'} (hα : α ∈ J) (x : V T') :
    weight hL hiL ν DL (simpleRelativeRoots iL' ν) α x =
      weight hG hi ν D' (simpleRelativeRoots i' ν) α (x - levelProjection hG hi ν D' J x) := by
  have hJL : J ⊆ simpleRelativeRoots iL' ν := he ▸ subset_rfl
  have hproj := (nestedProjectedCoroots hG hi hL hiL j D' DL hc hν hνL J hJ hJL).1
  have hcen : levelProjection hL hiL ν DL J x ∈ rootAnnihilator T' J :=
    levelProjection_mem_rootAnnihilator hL hiL DL hνL hJL x
  rw [he]
  have h1 : weight hL hiL ν DL J α x =
      weight hL hiL ν DL J α (x - levelProjection hG hi ν D' J x) := by
    rw [← hproj, map_sub, weight_eq_zero_of_mem_rootAnnihilator hL hiL ν DL J α hcen, sub_zero]
  rw [h1]
  have hspan : x - levelProjection hG hi ν D' J x ∈ Submodule.span ℝ (D'.realCorootsOf J) :=
    sub_levelProjection_mem_span hG hi (ν := ν) D' J x
  rw [← weight_eq_of_mem_corootSubspace hG hi D' hν hJ subset_rfl hα hspan]
  generalize x - levelProjection hG hi ν D' J x = y at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    let β' : relativeRoots iL' :=
      ⟨β.val, simpleRelativeRoots_subset_relativeRoots iL' ν (hJL hβ)⟩
    rw [← sameTorus_realCoroot_eq hG hi j hc D' DL β' β rfl,
      weight_coroot hL hiL DL hνL hJL hα β' hβ,
      sameTorus_realCoroot_eq hG hi j hc D' DL β' β rfl]
    rw [weight_coroot hG hi D' hν hJ hα β hβ]
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul c y _ hy => simp only [map_smul, hy]

omit [NumberField F] in
/-- The intrinsic weights of the outer Levi are the ambient weights of the coroot part of the
vector along the outer Levi. -/
theorem intrinsicWeightCoordinate_eq (Tp : V T) (β : B) :
    (low).weightCoordinate L Tp β = w β.val (Tp - π Q.val Tp) := by
  let g := low
  have hr : simpleRelativeRoots g.i g.ν = Q.val := (fam.intrinsicStandardRootData Q).2.2.1
  have hc : g.i ≫ fam.l Q ≫ fam.p Q = fam.i := fam.torus_comp Q
  have hβQ : β.val ∈ Q.val := hr ▸ ((mem_relSimple g L β.val).mp β.property).1
  rw [weightCoordinate_eq g L Tp β]
  exact nestedWeight_eq fam.connectedReductive fam.maximalSplit g.connectedReductive
    g.maximalSplit (fam.l Q ≫ fam.p Q) D g.coroots hc fam.generic g.generic Q.property hr hβQ Tp

omit [NumberField F] in
private theorem mem_Q_of_mem_B (β : B) : β.val ∈ Q.val :=
  (fam.intrinsicStandardRootData Q).2.2.1 ▸
    ((mem_relSimple (low) L β.val).mp β.property).1

/-- A Levi simple root outside `I` as an ambient simple root outside `I`. -/
private def toOuter (β : B) : R :=
  ⟨β.val, (mem_relSimple fam I β.val).mpr
    ⟨Q.property (fam.mem_Q_of_mem_B hIQ β), ((mem_relSimple (low) L β.val).mp β.property).2⟩⟩

omit [NumberField F] in
private theorem toOuter_injective : Function.Injective (fam.toOuter hIQ) := by
  intro β β' h
  exact Subtype.ext (congrArg (fun x : R => x.val) h)

/-- An ambient simple root outside `I` and inside `Q` as a Levi simple root. -/
private def toInner (α : R) (hα : α.val ∈ Q.val) : B :=
  ⟨α.val, (mem_relSimple (low) L α.val).mpr
    ⟨(fam.intrinsicStandardRootData Q).2.2.1.symm ▸ hα, ((mem_relSimple fam I α.val).mp α.property).2⟩⟩

omit [NumberField F] in
private theorem toOuter_toInner (α : R) (hα : α.val ∈ Q.val) :
    fam.toOuter hIQ (fam.toInner hIQ α hα) = α := rfl

omit [NumberField F] in
/-- Projected simple coroots of the outer Levi at the level `L` are the ambient projected
simple coroots at the level `I`. -/
private theorem inner_projectedSimpleCoroot (β : B) :
    ((low).projectedSimpleCoroot L β).val = (fam.projectedSimpleCoroot I (fam.toOuter hIQ β)).val := by
  let g := low
  let βr : relativeRoots g.i := ⟨β.val, g.mem_relativeRoots_of_mem_relativeSimpleRoots L β⟩
  let αr : relativeRoots fam.i :=
    ⟨β.val, fam.mem_relativeRoots_of_mem_relativeSimpleRoots I (fam.toOuter hIQ β)⟩
  have hc : g.i ≫ fam.l Q ≫ fam.p Q = fam.i := fam.torus_comp Q
  change levelProjection g.connectedReductive g.maximalSplit g.ν g.coroots I.val (g.coroots.realCoroot βr) =
    levelProjection fam.connectedReductive fam.maximalSplit fam.ν D I.val ((D).realCoroot αr)
  exact (nestedProjectedCoroots fam.connectedReductive fam.maximalSplit g.connectedReductive
    g.maximalSplit (fam.l Q ≫ fam.p Q) D g.coroots hc fam.generic g.generic
    I.val I.property (L).property).2 βr αr rfl

omit [NumberField F] in
private theorem weightCoordinate_projectedSimpleCoroot (α β : R) :
    fam.weightCoordinate I (fam.projectedSimpleCoroot I β).val α = if α = β then 1 else 0 := by
  have h := fam.relativeSplitVector_weight I (Pi.single β 1) α
  rw [fam.relativeSplitVector_apply I] at h
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  exact h

omit [NumberField F] in
private theorem weightCoordinate_sum {κ : Type*} (s : Finset κ) (v : κ → V T) (α : R) :
    fam.weightCoordinate I (∑ k ∈ s, v k) α = ∑ k ∈ s, fam.weightCoordinate I (v k) α := by
  simp only [weightCoordinate, map_sum]

omit [NumberField F] in
private theorem weightCoordinate_smul (a : ℝ) (v : V T) (α : R) :
    fam.weightCoordinate I (a • v) α = a * fam.weightCoordinate I v α := by
  simp only [weightCoordinate, map_smul, smul_eq_mul]

omit [NumberField F] in
private theorem weightCoordinate_add (v v' : V T) (α : R) :
    fam.weightCoordinate I (v + v') α = fam.weightCoordinate I v α + fam.weightCoordinate I v' α := by
  simp only [weightCoordinate, map_add]

omit [NumberField F] in
private theorem weightCoordinate_sub (v v' : V T) (α : R) :
    fam.weightCoordinate I (v - v') α = fam.weightCoordinate I v α - fam.weightCoordinate I v' α := by
  simp only [weightCoordinate, map_sub]

omit [NumberField F] in
/-- The ambient weights at the level `I` of a lower split vector are its Levi coordinates. -/
private theorem weightCoordinate_innerSplit (c : B → ℝ) (α : R) :
    fam.weightCoordinate I (show V T from (low).relativeSplitVector L c) α =
      if h : α.val ∈ Q.val then c (fam.toInner hIQ α h) else 0 := by
  have hv : (show V T from (low).relativeSplitVector L c) =
      ∑ β, c β • (fam.projectedSimpleCoroot I (fam.toOuter hIQ β)).val := by
    change (low).relativeSplitVector L c = _
    rw [(low).relativeSplitVector_apply L c]
    exact Finset.sum_congr rfl fun β _ => by rw [fam.inner_projectedSimpleCoroot hIQ β]
  rw [hv, fam.weightCoordinate_sum]
  simp only [fam.weightCoordinate_smul, fam.weightCoordinate_projectedSimpleCoroot, mul_ite,
    mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (fam.toInner hIQ α h)]
    · exact ite_eq_left_of_eq_true _ _ (eq_true (fam.toOuter_toInner hIQ α h).symm)
    · intro β _ hβ
      refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
      intro hαβ
      apply hβ
      apply fam.toOuter_injective hIQ
      rw [fam.toOuter_toInner hIQ α h, hαβ]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · apply Finset.sum_eq_zero
    intro β _
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    intro hαβ
    apply h
    rw [hαβ]
    exact fam.mem_Q_of_mem_B hIQ β

omit [NumberField F] in
/-- The ambient coordinates at the level `I` of a nested split point whose Levi coordinates
are shifted by the intrinsic weights of `Tp`: the vertex of the translated face plus the
Levi coordinates. -/
private theorem nested_vertex (Tp : V T) (y : A → ℝ) (c : B → ℝ) (α : R) :
    fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) α =
      fam.weightCoordinate I (π I.val Tp + (fam.relativeSplitVector Q y - π Q.val Tp)) α +
        (if h : α.val ∈ Q.val then c (fam.toInner hIQ α h) else 0) := by
  have hα := (mem_relSimple fam I α.val).mp α.property
  unfold nestedRelativeSplitAdd
  dsimp only
  rw [fam.weightCoordinate_add, fam.weightCoordinate_innerSplit hIQ, fam.weightCoordinate_add,
    fam.weightCoordinate_sub]
  simp only [weightCoordinate_eq fam I]
  rw [weight_levelProjection_outside fam.connectedReductive fam.maximalSplit D fam.generic
    I.property hα.1 hα.2]
  split_ifs with h
  · rw [Pi.add_apply, fam.intrinsicWeightCoordinate_eq hIQ Tp (fam.toInner hIQ α h), map_sub]
    simp only [toInner]
    ring
  · rw [weight_levelProjection_outside fam.connectedReductive fam.maximalSplit D fam.generic
      Q.property hα.1 h]
    ring

/-- The Levi simple roots outside `I` correspond to the face coordinates indexed by `Q`. -/
private def faceEquiv {n : ℕ} (e : Fin n ≃ R) :
    B ≃ {a : Fin n // a ∈ fam.relativeConeFace I e Q} where
  toFun β := ⟨e.symm (fam.toOuter hIQ β), by
    change (e (e.symm (fam.toOuter hIQ β))).val ∈ Q.val
    rw [e.apply_symm_apply]
    exact fam.mem_Q_of_mem_B hIQ β⟩
  invFun j := fam.toInner hIQ (e j.val) j.property
  left_inv β := by
    apply Subtype.ext
    change (e (e.symm (fam.toOuter hIQ β))).val = β.val
    rw [e.apply_symm_apply]
    rfl
  right_inv j := by
    apply Subtype.ext
    change e.symm (fam.toOuter hIQ (fam.toInner hIQ (e j.val) j.property)) = j.val
    rw [fam.toOuter_toInner hIQ, e.symm_apply_apply]

omit [NumberField F] in
private theorem faceEquiv_apply_val {n : ℕ} (e : Fin n ≃ R) (β : B) :
    e (fam.faceEquiv hIQ e β).val = fam.toOuter hIQ β :=
  e.apply_symm_apply _

omit [NumberField F] in
private theorem sum_fiber_mul {J : Type*} [Fintype J] {n : ℕ} (i : J ↪ Fin n) (f : Fin n → ℂ)
    (u : J → ℂ) :
    ∑ a, f a * ∑ j ∈ Finset.univ.filter (fun j => i j = a), u j = ∑ j, f (i j) * u j := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun j => i j) (fun j => f (i j) * u j)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

omit [NumberField F] in
private theorem sum_filter_subtype {n : ℕ} (S : Set (Fin n)) (u : {a // a ∈ S} → ℂ) (a : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j => (Function.Embedding.subtype (· ∈ S)) j = a), u j =
      if h : a ∈ S then u ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · intro j hj hja
      exact absurd (Subtype.ext (Finset.mem_filter.mp hj).2) hja
    · intro hm
      simp at hm
  · apply Finset.sum_eq_zero
    intro j hj
    exact absurd ((Finset.mem_filter.mp hj).2 ▸ j.property) h

/-- The vertex of the translated face over a split point, in the coordinates `e`. -/
private def facePlacement {n : ℕ} (e : Fin n ≃ R) (Tp : V T) (y : A → ℝ) (a : Fin n) : ℝ :=
  fam.weightCoordinate I (π I.val Tp + (fam.relativeSplitVector Q y - π Q.val Tp)) (e a)

/-- The integrand of the relative face integral of one exponent at a split point. -/
private def faceTerm {n : ℕ} (e : Fin n ≃ R) (Tp : V T) (d : fam.UnitaryPairingExpansion I)
    (lam : AdelicGroupPoints.ComplexCharacterParameter F (fam.P I)) (y : A → ℝ) : ℂ :=
  Complex.exp (∑ a, (fam.corootValue I lam ∘ e) a * (fam.facePlacement (Q := Q) e Tp y a : ℂ)) *
    negativeOrthantRegularizedIntegral
      (fun j => (fam.corootValue I lam ∘ e)
        ((Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q)) j))
      (translatedFacePolynomial (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q))
        (MvPolynomial.rename e.symm (d.coefficient lam)) (fam.facePlacement (Q := Q) e Tp y))

omit [NumberField F] in
private theorem faceTerm_eq_orthantTerm {n : ℕ} (e : Fin n ≃ R) (Tp : V T)
    (d : fam.UnitaryPairingExpansion I) (lam : AdelicGroupPoints.ComplexCharacterParameter F (fam.P I))
    (y : A → ℝ) :
    fam.faceTerm (Q := Q) e Tp d lam y =
      regularizedOrthantTerm 0
        (Complex.exp (∑ a, (fam.corootValue I lam ∘ e) a * (fam.facePlacement (Q := Q) e Tp y a : ℂ)) •
          MvPolynomial.rename (fam.faceEquiv hIQ e).symm
            (translatedFacePolynomial (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q))
              (MvPolynomial.rename e.symm (d.coefficient lam)) (fam.facePlacement (Q := Q) e Tp y)))
        (fun β => fam.corootValue I lam (fam.toOuter hIQ β)) := by
  simp only [regularizedOrthantTerm, polynomialShift_zero, negOrthant_smul, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, Complex.exp_zero, one_mul]
  unfold faceTerm
  congr 1
  have hz : (fun β => fam.corootValue I lam (fam.toOuter hIQ β)) =
      (fun j : {a // a ∈ fam.relativeConeFace I e Q} => (fam.corootValue I lam ∘ e) j.val) ∘
        fam.faceEquiv hIQ e := by
    funext β
    simp only [Function.comp_apply, fam.faceEquiv_apply_val]
  rw [hz, negOrthant_reindex]
  rfl

omit [NumberField F] in
private theorem face_coordinate {n : ℕ} (e : Fin n ≃ R) (Tp : V T) (y : A → ℝ) (c : B → ℝ)
    (a : Fin n) :
    ((fam.facePlacement (Q := Q) e Tp y a : ℝ) : ℂ) +
      ∑ j ∈ Finset.univ.filter
          (fun j => (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q)) j = a),
        (((c ∘ (fam.faceEquiv hIQ e).symm) j : ℝ) : ℂ) =
    ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) (e a) : ℝ) : ℂ) := by
  rw [sum_filter_subtype, fam.nested_vertex hIQ Tp y c (e a)]
  split_ifs with h1 h2 h2
  · push_cast
    rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · push_cast
    rfl

omit [NumberField F] in
private theorem face_eval {n : ℕ} (e : Fin n ≃ R) (Tp : V T) (d : fam.UnitaryPairingExpansion I)
    (lam : AdelicGroupPoints.ComplexCharacterParameter F (fam.P I)) (y : A → ℝ) (c : B → ℝ) :
    Complex.exp (∑ β, (c β : ℂ) * fam.corootValue I lam (fam.toOuter hIQ β)) *
      MvPolynomial.eval (fun β => (c β : ℂ))
        (Complex.exp (∑ a, (fam.corootValue I lam ∘ e) a * (fam.facePlacement (Q := Q) e Tp y a : ℂ)) •
          MvPolynomial.rename (fam.faceEquiv hIQ e).symm
            (translatedFacePolynomial (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q))
              (MvPolynomial.rename e.symm (d.coefficient lam)) (fam.facePlacement (Q := Q) e Tp y))) =
    Complex.exp (∑ α, ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) α : ℝ) : ℂ) *
        fam.corootValue I lam α) *
      MvPolynomial.eval
        (fun α => ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) α : ℝ) : ℂ))
        (d.coefficient lam) := by
  have hcoord := fam.face_coordinate hIQ e Tp y c
  rw [MvPolynomial.smul_eval, MvPolynomial.eval_rename,
    show ((fun β => (c β : ℂ)) ∘ (fam.faceEquiv hIQ e).symm) =
      fun j => (((c ∘ (fam.faceEquiv hIQ e).symm) j : ℝ) : ℂ) from rfl,
    eval_translatedFacePolynomial, MvPolynomial.eval_rename]
  have hfun : ((fun a => ((fam.facePlacement (Q := Q) e Tp y a : ℝ) : ℂ) +
      ∑ j ∈ Finset.univ.filter
          (fun j => (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q)) j = a),
        (((c ∘ (fam.faceEquiv hIQ e).symm) j : ℝ) : ℂ)) ∘ e.symm) =
      fun α => ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) α : ℝ) : ℂ) := by
    funext α
    have h := hcoord (e.symm α)
    rw [e.apply_symm_apply] at h
    exact h
  rw [hfun]
  have hsum :
      ∑ α, ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) α : ℝ) : ℂ) *
          fam.corootValue I lam α =
        ∑ β, (c β : ℂ) * fam.corootValue I lam (fam.toOuter hIQ β) +
          ∑ a, (fam.corootValue I lam ∘ e) a * (fam.facePlacement (Q := Q) e Tp y a : ℂ) := by
    calc
      _ = ∑ a, ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) (e a) : ℝ) : ℂ) *
            fam.corootValue I lam (e a) :=
        (Equiv.sum_comp e (fun α =>
          ((fam.nestedRelativeSplitAdd hIQ (y, c + (low).weightCoordinate L Tp) α : ℝ) : ℂ) *
            fam.corootValue I lam α)).symm
      _ = ∑ a, (fam.corootValue I lam (e a) * ((fam.facePlacement (Q := Q) e Tp y a : ℝ) : ℂ) +
            fam.corootValue I lam (e a) *
              ∑ j ∈ Finset.univ.filter
                (fun j => (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q)) j = a),
              (((c ∘ (fam.faceEquiv hIQ e).symm) j : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hcoord a]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, add_comm]
        congr 1
        rw [sum_fiber_mul, ← Equiv.sum_comp (fam.faceEquiv hIQ e)]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rw [show (Function.Embedding.subtype (· ∈ fam.relativeConeFace I e Q))
            (fam.faceEquiv hIQ e β) = (fam.faceEquiv hIQ e β).val from rfl,
          fam.faceEquiv_apply_val hIQ e β, mul_comm]
  rw [hsum, Complex.exp_add]
  ring

omit [NumberField F] in
/-- Pointwise identity: the lower regularized cone integral at a split point is the sum over
the exponents of the ambient data of the face integrands. -/
private theorem regularizedConeIntegral_eq_sum_faceTerm {n : ℕ} (e : Fin n ≃ R) (Tp : V T)
    (d : fam.UnitaryPairingExpansion I) (hd : d.IsRegular) (y : A → ℝ)
    (E : (low).UnitaryPairingExpansion L) (hE : E.IsRegular)
    (heval : ∀ c, E.eval c = d.eval (fam.nestedRelativeSplitAdd hIQ (y, c))) :
    E.regularizedConeIntegral Tp = ∑ lam ∈ d.exponents, fam.faceTerm (Q := Q) e Tp d lam y := by
  have hL : E.regularizedConeIntegral Tp = ∑ mu ∈ E.exponents,
      regularizedOrthantTerm 0
        (Complex.exp (∑ β, ((low).weightCoordinate L Tp β : ℂ) * (low).corootValue L mu β) •
          polynomialShift ((low).weightCoordinate L Tp) (E.coefficient mu))
        ((low).corootValue L mu) := by
    unfold UnitaryPairingExpansion.regularizedConeIntegral
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [← regularizedOrthantTerm_eq_vertex_zero]
    rfl
  rw [hL]
  simp only [fam.faceTerm_eq_orthantTerm hIQ e Tp d]
  refine sum_regularizedOrthantTerm_eq_of_eval_eq _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ 0
  · intro mu hmu β
    simp [corootValue, AdelicGroupPoints.complexParameterPairing_re, E.unitary mu hmu]
  · intro lam hlam β
    simp [corootValue, AdelicGroupPoints.complexParameterPairing_re, d.unitary lam hlam]
  · intro mu hmu β
    exact hE mu hmu β
  · intro lam hlam β
    exact hd lam hlam (fam.toOuter hIQ β)
  · intro c
    have hlow : (∑ mu ∈ E.exponents, Complex.exp (∑ β, (c β : ℂ) * (low).corootValue L mu β) *
        MvPolynomial.eval (fun β => (c β : ℂ))
          (Complex.exp (∑ β, ((low).weightCoordinate L Tp β : ℂ) * (low).corootValue L mu β) •
            polynomialShift ((low).weightCoordinate L Tp) (E.coefficient mu))) =
        E.eval (c + (low).weightCoordinate L Tp) := by
      unfold UnitaryPairingExpansion.eval
      refine Finset.sum_congr rfl fun mu _ => ?_
      rw [MvPolynomial.smul_eval, eval_polynomialShift]
      have hs : ∑ β, (((c + (low).weightCoordinate L Tp) β : ℝ) : ℂ) * (low).corootValue L mu β =
          ∑ β, (c β : ℂ) * (low).corootValue L mu β +
            ∑ β, ((low).weightCoordinate L Tp β : ℂ) * (low).corootValue L mu β := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [Pi.add_apply, Complex.ofReal_add]
        ring
      rw [hs, Complex.exp_add]
      simp only [Pi.add_apply]
      ring
    rw [hlow, heval]
    unfold UnitaryPairingExpansion.eval
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [fam.face_eval hIQ e Tp d lam y c]

omit [NumberField F] in
private theorem continuous_negOrthant_map_eval {J : Type*} [Fintype J] {n : ℕ} (z : J → ℂ)
    (Tm : MvPolynomial J (MvPolynomial (Fin n) ℂ)) :
    Continuous (fun b : Fin n → ℝ => negativeOrthantRegularizedIntegral z
      (MvPolynomial.map (MvPolynomial.eval (fun a => (b a : ℂ))) Tm)) := by
  have h (b : Fin n → ℝ) : negativeOrthantRegularizedIntegral z
      (MvPolynomial.map (MvPolynomial.eval (fun a => (b a : ℂ))) Tm) =
      ∑ k ∈ Tm.support, MvPolynomial.eval (fun a => (b a : ℂ)) (Tm.coeff k) *
        ∏ j, orthantFactor (k j) (z j) := by
    unfold negativeOrthantRegularizedIntegral
    rw [Finset.sum_subset (MvPolynomial.support_map_subset _ Tm)
      (fun k _ hk => by rw [MvPolynomial.notMem_support_iff.mp hk, zero_mul])]
    exact Finset.sum_congr rfl fun k _ => by rw [MvPolynomial.coeff_map]
  simp only [h]
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul ?_ continuous_const
  exact (MvPolynomial.continuous_eval (Tm.coeff k)).comp
    (continuous_pi fun a => Complex.continuous_ofReal.comp (continuous_apply a))

omit [NumberField F] in
private theorem continuous_facePlacement {n : ℕ} (e : Fin n ≃ R) (Tp : V T) :
    Continuous (fun y : A → ℝ => fam.facePlacement (Q := Q) e Tp y) := by
  apply continuous_pi
  intro a
  let Lw := ((w (e a).val).comp (fam.relativeSplitVector Q)).toContinuousLinearMap
  have h (y : A → ℝ) : fam.facePlacement (Q := Q) e Tp y a =
      w (e a).val (π I.val Tp) + (Lw y - w (e a).val (π Q.val Tp)) := by
    simp only [facePlacement, weightCoordinate_eq fam I, map_add, map_sub]
    rfl
  simp only [h]
  exact continuous_const.add (Lw.continuous.sub continuous_const)

omit [NumberField F] in
private theorem continuous_faceTerm {n : ℕ} (e : Fin n ≃ R) (Tp : V T)
    (d : fam.UnitaryPairingExpansion I) (lam : AdelicGroupPoints.ComplexCharacterParameter F (fam.P I)) :
    Continuous (fun y : A → ℝ => fam.faceTerm (Q := Q) e Tp d lam y) := by
  have hb := fam.continuous_facePlacement (Q := Q) e Tp
  unfold faceTerm
  refine Continuous.mul ?_ ?_
  · refine Complex.continuous_exp.comp (continuous_finsetSum _ fun a _ => continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp ((continuous_apply a).comp hb)
  · unfold translatedFacePolynomial
    exact (continuous_negOrthant_map_eval _ _).comp hb

private theorem integrableOn_faceTerm {n : ℕ} (e : Fin n ≃ R) {Tp : V T}
    (hT : Tp ∈ (D).realCorootSpan) (S : V T) (d : fam.UnitaryPairingExpansion I)
    (lam : AdelicGroupPoints.ComplexCharacterParameter F (fam.P I)) :
    IntegrableOn (fun y => fam.faceTerm (Q := Q) e Tp d lam y)
      (fam.characteristicCorootSplitShell Q Tp S) := by
  obtain ⟨hK, hae⟩ := fam.relativeSplitBaseChart Q Tp S hT
  exact ((fam.continuous_faceTerm e Tp d lam).continuousOn.integrableOn_compact hK).congr_set_ae hae

omit [NumberField F] in
/-- The relative face integral of `I` along `Q` as an integral over the split shell of `Q`
of the face integrands. -/
private theorem relativeFaceIntegral_eq_sum_integral (d : fam.UnitaryPairingExpansion I)
    (Tp S : V T) :
    d.relativeFaceIntegral hIQ Tp S = ∑ lam ∈ d.exponents,
      ∫ y in fam.characteristicCorootSplitShell Q Tp S,
        fam.faceTerm (Q := Q) (Fintype.equivFin (R : Type)).symm Tp d lam y := by
  let e := (Fintype.equivFin (R : Type)).symm
  let q := fam.relativeConeSplitIndex I e hIQ
  let σ := MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) q
  have hσ : (fun (x : {a : Fin (Fintype.card R) // a ∉ fam.relativeConeFace I e Q} → ℝ) (α : A) =>
      x (q.symm α)) = ⇑σ := by
    funext x α
    have ha := MeasurableEquiv.piCongrLeft_apply_apply q (β := fun _ : A => ℝ) x (q.symm α)
    rw [q.apply_symm_apply] at ha
    exact ha.symm
  unfold UnitaryPairingExpansion.relativeFaceIntegral
  dsimp only
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : A => ℝ) q).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)]
  have hsb : fam.relativeConeFaceStrictBase I e hIQ Tp S =
      ⇑σ ⁻¹' fam.characteristicCorootSplitShell Q Tp S := by
    rw [← hσ]
    rfl
  unfold regularizedAffineFaceIntegral
  change (∫ x, _ ∂(volume.restrict (fam.relativeConeFaceStrictBase I e hIQ Tp S))) = _
  rw [hsb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change _ = fam.faceTerm (Q := Q) e Tp d lam (σ x)
  rw [← hσ]
  rfl

/-- **Relative face integrals from lower regularized cone integrals.** Let `I ≤ Q` be standard
indices, `d` regular unitary exponential-polynomial data on `I`, and `E y` regular unitary
data on the Levi index `L = I` of the intrinsic family of `M_Q`, for every split point `y` of
`Q`, whose values are those of `d` at the nested split points:
`(E y).eval c = d.eval (nestedRelativeSplitAdd (y, c))`. Then for `Tp` in the coroot span and
every `S`, the lower regularized cone integrals at `Tp` are integrable on the split shell of `Q`
between `Tp` and `Tp + S`, and their integral is the relative face integral of `d` along `Q`. -/
def LeviFaceIntegralStatement : Prop :=
  have := ‹NumberField F›;
  ∀ (d : fam.UnitaryPairingExpansion I) (E : (A → ℝ) → (low).UnitaryPairingExpansion L),
    d.IsRegular → (∀ y, (E y).IsRegular) →
    (∀ y c, (E y).eval c = d.eval (fam.nestedRelativeSplitAdd hIQ (y, c))) →
    ∀ Tp S : V T, Tp ∈ (D).realCorootSpan →
      IntegrableOn (fun y => (E y).regularizedConeIntegral Tp)
          (fam.characteristicCorootSplitShell Q Tp S) ∧
        ∫ y in fam.characteristicCorootSplitShell Q Tp S, (E y).regularizedConeIntegral Tp =
          d.relativeFaceIntegral hIQ Tp S

/-- Presentation independence of regularized integrals writes the lower cone integral at each
split point as the sum of the face integrands. The split shell itself need not be compact (in
split rank one with `Q = ∅` it is a half-open interval), but it agrees almost everywhere with a
compact cell (`relativeSplitBaseChart`), on which the continuous face integrands are integrable;
the measure-preserving change of base coordinates then gives the integral identity. -/
theorem leviFaceIntegral : fam.LeviFaceIntegralStatement hIQ := by
  intro d E hd hE heval Tp S hT
  let e := (Fintype.equivFin (R : Type)).symm
  have hfun : (fun y => (E y).regularizedConeIntegral Tp) =
      fun y => ∑ lam ∈ d.exponents, fam.faceTerm (Q := Q) e Tp d lam y :=
    funext fun y => fam.regularizedConeIntegral_eq_sum_faceTerm hIQ e Tp d hd y (E y) (hE y)
      (heval y)
  have hint : ∀ lam ∈ d.exponents, IntegrableOn (fun y => fam.faceTerm (Q := Q) e Tp d lam y)
      (fam.characteristicCorootSplitShell Q Tp S) :=
    fun lam _ => fam.integrableOn_faceTerm e hT S d lam
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint, fam.relativeFaceIntegral_eq_sum_integral hIQ d Tp S]

end Langlands.Global.StandardParabolicFamily
