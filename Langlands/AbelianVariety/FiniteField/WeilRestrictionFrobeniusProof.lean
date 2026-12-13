import Langlands.AbelianVariety.FiniteField.WeilRestrictionFrobeniusStatement
import Langlands.AbelianScheme.FiniteSeparableWeilRestrictionProof
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange
import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Langlands.AbelianScheme.FieldPointedMorphismRigidityProof
import WeilConjectures.AlgebraicGeometry.FormallyUnramifiedSections

/-! # Frobenius minimal polynomial of the Weil restriction -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.WeilRestriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k K : Type} [Field k] [Field K] [Finite k] [Finite K] [Algebra k K]

private theorem frob_ne (k K : Type) [Field k] [Field K] [Finite k] [Finite K]
    [Algebra k K] (i : ℕ) (hi : 0 < i) (hi' : i < Module.finrank k K) :
    (Spec.algebraMap k K).absoluteFrobenius i ≠ 𝟙 _ := by
  let := Fintype.ofFinite k
  intro h
  have he : (FiniteField.frobeniusAlgHom k K) ^ i = 1 := by
    rw [Scheme.Hom.absoluteFrobenius, Scheme.iterateFrobenius_Spec _ _ (by
      change (ringChar k : K) = 0
      rw [← map_natCast (algebraMap k K), ringChar.Nat.cast_ringChar, map_zero]),
      ← Spec.map_id] at h
    ext x
    have hh := congrArg (fun e => e.hom x) (Spec.map_injective h)
    simp only [CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply, pow_mul,
      FiniteField.ringChar_pow_log_card, CommRingCat.hom_id, RingHom.id_apply] at hh
    rw [Nat.card_eq_fintype_card] at hh
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
    exact hh
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [FiniteField.orderOf_frobeniusAlgHom] at hd
  exact hi'.not_ge (Nat.le_of_dvd hi hd)

/-- Prescribe a morphism on a clopen subscheme and use a given morphism elsewhere. -/
private theorem glue {X Y S : Scheme} (s : X ⟶ Y) [IsOpenImmersion s] [IsClosedImmersion s]
    (f : X ⟶ S) (g : Y ⟶ S) :
    ∃ h : Y ⟶ S, s ≫ h = f ∧
      (∀ {Z : Scheme} (u : Z ⟶ Y), Disjoint (Set.range u) (Set.range s) → u ≫ h = u ≫ g) ∧
      ∀ {T : Scheme} (p : S ⟶ T), f ≫ p = s ≫ g ≫ p → h ≫ p = g ≫ p := by
  let V : Y.Opens := ⟨(Set.range s)ᶜ, (s.isClosedEmbedding.isClosed_range).isOpen_compl⟩
  have hc : IsCompl s.opensRange V.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact ⟨disjoint_iff_inf_le.mpr (fun x hx => (hx.2 hx.1).elim),
      codisjoint_iff_le_sup.mpr (fun x _ => Classical.em (x ∈ Set.range s))⟩
  obtain ⟨e⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl s V.ι hc
  let h := BinaryCofan.IsColimit.desc e f (V.ι ≫ g)
  have h₁ : s ≫ h = f := BinaryCofan.IsColimit.inl_desc e _ _
  have h₂ : V.ι ≫ h = V.ι ≫ g := BinaryCofan.IsColimit.inr_desc e _ _
  refine ⟨h, h₁, ?_, ?_⟩
  · intro Z u hu
    have hr : Set.range u ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      exact Set.disjoint_left.mp hu
    rw [← IsOpenImmersion.lift_fac V.ι u hr, Category.assoc, h₂, Category.assoc]
  · intro T p hp
    apply BinaryCofan.IsColimit.hom_ext e
    · change s ≫ h ≫ p = s ≫ g ≫ p
      rw [← Category.assoc, h₁, hp]
    · change V.ι ≫ h ≫ p = V.ι ≫ g ≫ p
      rw [← Category.assoc, h₂, Category.assoc]

private theorem etaleBase (k K : Type) [Field k] [Field K] [Finite k] [Finite K]
    [Algebra k K] : Etale (Spec.algebraMap k K) := by
  have : Algebra.Etale k K :=
    ⟨Algebra.FormallyEtale.of_isSeparable k K,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).2
      (RingHom.etale_algebraMap.mpr inferInstance)

local notation "b" => Spec.algebraMap k K

/-- Detect disjointness by mapping to the two graphs in `Spec K ×[Spec k] Spec K`. -/
private theorem offDiagonal {X : Scheme} (t : X ⟶ Spec (.of K))
    (s u : X ⟶ pullback (t ≫ b) b)
    (hs : s ≫ pullback.fst _ _ = 𝟙 X) (hs' : s ≫ pullback.snd _ _ = t)
    (i : ℕ) (hi : 0 < i) (hi' : i < Module.finrank k K)
    (hu : u ≫ pullback.fst _ _ = (t ≫ b).absoluteFrobenius i)
    (hu' : u ≫ pullback.snd _ _ = t) :
    Disjoint (Set.range u) (Set.range s) := by
  have : Etale b := etaleBase k K
  let r := pullback.lift (pullback.fst (t ≫ b) b ≫ t) (pullback.snd (t ≫ b) b)
    (by rw [Category.assoc, pullback.condition])
  let σ := (b).absoluteFrobenius i
  let φ := pullback.lift σ (𝟙 _) (show σ ≫ b = 𝟙 _ ≫ b by simp [σ])
  have hus : u ≫ r = t ≫ φ := by
    apply pullback.hom_ext <;> simp only [r, φ, σ, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, ← Category.assoc u (pullback.fst _ _) t, hu, hu',
      Scheme.Hom.absoluteFrobenius_naturality, Category.comp_id]
  have hss : s ≫ r = t ≫ pullback.diagonal b := by
    apply pullback.hom_ext <;> simp only [r, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, ← Category.assoc s (pullback.fst _ _) t, hs, hs',
      Category.id_comp, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id]
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  have hxy : φ (t x) = pullback.diagonal b (t y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hus, ← hss,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, he]
  have eq := FormallyUnramified.eq_of_comp_eq_id_of_apply_eq (pullback.snd b b)
    (show φ ≫ pullback.snd b b = 𝟙 _ by simp [φ]) (pullback.diagonal_snd b) hxy
  apply frob_ne k K i hi hi'
  simpa [φ, σ] using congrArg (· ≫ pullback.fst b b) eq

omit [Finite K] in
/-- Point a morphism by translation, preserving all composites that are homomorphisms. -/
private theorem normalize {B C : AbelianScheme (Spec (.of K))} (p : B.X ⟶ C.X) :
    ∃ δ : B ⟶ C, ∀ (f : C ⟶ B) (g : B ⟶ B),
      p ≫ (groupHom f).hom.hom = (groupHom g).hom.hom → δ ≫ f = g := by
  let q := p * ((1 : B.X ⟶ B.X) ≫ p)⁻¹
  have hq : η[B.X] ≫ q = η[C.X] := by
    simp only [q, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, MonObj.comp_one]
    change (η[B.X] ≫ p) * ((1 : 𝟙_ _ ⟶ B.X) ≫ p)⁻¹ = _
    have he (A : AbelianScheme (Spec (.of K))) : (1 : 𝟙_ _ ⟶ A.X) = η[A.X] := by
      change CartesianMonoidalCategory.toUnit _ ≫ η[A.X] = _
      rw [show CartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (.of K)))) = 𝟙 _ from
        Over.mkIdTerminal.hom_ext _ _, Category.id_comp]
    rw [he B, mul_inv_cancel, he C]
  have : IsMonHom q := fieldPointedMorphismRigidity K B.toGrp C.toGrp B.isAbelian
    inferInstance inferInstance inferInstance q hq
  refine ⟨Additive.ofMul (Grp.homMk q), ?_⟩
  intro f g h
  apply Additive.toMul.injective
  apply Grp.hom_ext
  change q ≫ (groupHom f).hom.hom = (groupHom g).hom.hom
  simp [q, MonObj.mul_comp, GrpObj.inv_comp, h]

variable {A : AbelianScheme (Spec (.of k))} {B : AbelianScheme (Spec (.of K))}
    (ε : (baseChange (Spec.algebraMap k K)).obj A ⟶ B)
    (hε : ∀ T : Over (Spec (.of k)), Function.Bijective (fun p : T ⟶ A.X =>
       (Over.pullback (Spec.algebraMap k K)).map p ≫ (groupHom ε).hom.hom))

private abbrev proj (i : ℕ) := (baseChange b).map ((fieldFrobenius A) ^ i).asHom ≫ ε

include hε in
/-- The diagonal summand of the test scheme gives a section separating the first
`[K:k]` powers of Frobenius after projection by the counit. -/
private theorem section_exists :
    ∃ δ : B ⟶ (baseChange b).obj A, δ ≫ ε = 𝟙 B ∧
      ∀ i : ℕ, 0 < i → i < Module.finrank k K → δ ≫ proj ε i = 0 := by
  let t := B.X.hom
  let T := Over.mk (t ≫ b)
  let P := (Over.pullback b).obj T
  let s := pullback.lift (𝟙 B.X.left) t (show 𝟙 _ ≫ (t ≫ b) = t ≫ b by simp)
  have hs : s ≫ pullback.fst (t ≫ b) b = 𝟙 _ := pullback.lift_fst ..
  have hs' : s ≫ pullback.snd (t ≫ b) b = t := pullback.lift_snd ..
  have : Etale b := etaleBase k K
  have : IsOpenImmersion s := FormallyUnramified.isOpenImmersion_of_comp_eq_id _ _ hs
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ pullback.fst (t ≫ b) b) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp _ (pullback.fst (t ≫ b) b)
  let z : P.left ⟶ B.X.left := P.hom ≫ η[B.X].left
  have hz : z ≫ t = P.hom := by
    dsimp only [z, t]
    rw [Category.assoc]
    rw [Over.w]; exact Category.comp_id _
  obtain ⟨h, hd, hoff, hw⟩ := glue s (𝟙 _) z
  have hh : h ≫ t = P.hom := (hw t (by rw [hz, Category.id_comp]; exact hs'.symm)).trans hz
  obtain ⟨p, hp⟩ := (hε T).2 (Over.homMk h hh)
  have he : ((Over.pullback b).map p).left ≫ hom ε = h := congrArg Over.Hom.left hp
  let a := s ≫ ((Over.pullback b).map p).left
  have ha : a ≫ ((Over.pullback b).obj A.X).hom = t := by
    dsimp only [a]
    rw [Category.assoc, Over.w ((Over.pullback b).map p)]
    exact hs'
  obtain ⟨δ, hδ⟩ := normalize (B := B) (C := (baseChange b).obj A) (Over.homMk a ha)
  refine ⟨δ, hδ ε _ ?_, fun i hi hi' => hδ (proj ε i) _ ?_⟩
  · apply Over.OverMorphism.ext
    change a ≫ hom ε = 𝟙 _
    dsimp only [a]
    rw [Category.assoc, he, hd]
  · apply Over.OverMorphism.ext
    let F := (t ≫ b).absoluteFrobenius i
    let u := pullback.lift F t (show F ≫ (t ≫ b) = t ≫ b by simp [F])
    have hu : u ≫ pullback.fst (t ≫ b) b = F := pullback.lift_fst ..
    have hu' : u ≫ pullback.snd (t ≫ b) b = t := pullback.lift_snd ..
    have eq : a ≫ hom ((baseChange b).map ((fieldFrobenius A) ^ i).asHom) =
        u ≫ ((Over.pullback b).map p).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, ConnectedEtaleRationalHomDescent.hom_baseChange_map_fst,
          hom_fieldFrobenius_pow, Category.assoc u]
        dsimp only [a]
        have hpf : ((Over.pullback b).map p).left ≫ pullback.fst A.X.hom b =
            pullback.fst (t ≫ b) b ≫ p.left := pullback.lift_fst ..
        rw [Category.assoc, ← Category.assoc ((Over.pullback b).map p).left, hpf,
          ← Category.assoc u, hu, Category.assoc, ← Category.assoc s, hs, Category.id_comp]
        simpa only [Over.w p] using!
          (Scheme.Hom.absoluteFrobenius_naturality p.left A.X.hom i).symm
      · rw [Category.assoc, Category.assoc u]
        exact (congrArg (a ≫ ·) (Over.w (groupHom ((baseChange b).map
          ((fieldFrobenius A) ^ i).asHom)).hom.hom)).trans (ha.trans (hu'.symm.trans
            (congrArg (u ≫ ·) (Over.w ((Over.pullback b).map p)).symm)))
    change a ≫ hom ((baseChange b).map ((fieldFrobenius A) ^ i).asHom) ≫ hom ε = t ≫ η[B.X].left
    rw [← Category.assoc, eq, Category.assoc, he,
      hoff u (offDiagonal t s u hs hs' i hi hi' hu hu')]
    exact (Category.assoc u P.hom η[B.X].left).symm.trans (congrArg (· ≫ η[B.X].left) hu')

private theorem proj_add (i : ℕ) :
    proj ε (i + Module.finrank k K) = proj ε i ≫ (fieldFrobenius B).asHom := by
  unfold proj
  rw [pow_add, ← (Commute.pow_pow_self (fieldFrobenius A) (Module.finrank k K) i).eq,
    CategoryTheory.End.mul_asHom, Functor.map_comp, Category.assoc,
    baseChange_map_fieldFrobenius_pow, fieldFrobenius_naturality, Category.assoc]

omit [Finite K] in
private theorem proj_zero : proj ε 0 = ε := by
  rw [proj, pow_zero, CategoryTheory.End.one_asHom, (baseChange b).map_id, Category.id_comp]

private theorem proj_mul_add (n i : ℕ) :
    proj ε (Module.finrank k K * n + i) = proj ε i ≫ ((fieldFrobenius B) ^ n).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, proj_add, ih, pow_succ',
      CategoryTheory.End.mul_asHom, Category.assoc]

private theorem shift_proj (δ : B ⟶ (baseChange b).obj A)
    (hδ : δ ≫ ε = 𝟙 B)
    (hoff : ∀ i : ℕ, 0 < i → i < Module.finrank k K → δ ≫ proj ε i = 0)
    (i j : ℕ) (hi : i < Module.finrank k K) (hj : j < Module.finrank k K) :
    δ ≫ proj ε (Module.finrank k K - i + j) =
      if j = i then (fieldFrobenius B).asHom else 0 := by
  split
  next h =>
    subst j
    rw [Nat.sub_add_cancel hi.le, ← Nat.zero_add (Module.finrank k K), proj_add, proj_zero,
      ← Category.assoc, hδ, Category.id_comp]
  next h =>
    rcases lt_or_gt_of_ne h with h | h
    · exact hoff _ (by omega) (by omega)
    · rw [show Module.finrank k K - i + j = j - i + Module.finrank k K by omega,
        proj_add, ← Category.assoc, hoff _ (by omega) (by omega), Limits.zero_comp]

section Linear

variable {S T : Scheme} {U V : AbelianScheme S} {W : AbelianScheme T}

private def extend (F : (W ⟶ W) →+ (U ⟶ V)) : End0 W →ₗ[ℚ] Hom0 U V :=
  (F.toIntLinearMap.baseChange ℚ).comp
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of W)).toLinearMap

private theorem extend_injective {F : (W ⟶ W) →+ (U ⟶ V)} (hf : Function.Injective F) :
    Function.Injective (extend F) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) F.toIntLinearMap hf).comp
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of W)).injective

private theorem extend_pow (F : (W ⟶ W) →+ (U ⟶ V)) (x : End W) (n : ℕ) :
    extend F (endToEnd0 W x ^ n) = homToHom0 (F (x ^ n).asHom) := by
  rw [← map_pow]
  rfl

end Linear

private def testA : (A ⟶ A) →+ ((baseChange b).obj A ⟶ B) :=
  (Preadditive.rightComp _ ε).comp (baseChange b).mapAddHom

include hε in
omit [Finite k] [Finite K] in
private theorem testA_injective : Function.Injective (testA ε) := by
  intro x y he
  have h : (groupHom x).hom.hom = (groupHom y).hom.hom :=
    (hε A.X).1 (congrArg (fun f => (groupHom f).hom.hom) he)
  exact congrArg Additive.ofMul (Grp.hom_ext _ _ h)

omit [Finite k] [Algebra k K] in
private theorem testB_injective (B : AbelianScheme (Spec (.of K))) :
    Function.Injective (Preadditive.leftComp B (fieldFrobenius B).asHom) := by
  intro x y he
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ B.X.hom
  have : Surjective (B.X.hom.absoluteFrobenius 1) := ⟨fun x => ⟨x, rfl⟩⟩
  apply ext_of_isDominant_of_isSeparated B.X.hom ((Over.w _).trans (Over.w _).symm)
    (B.X.hom.absoluteFrobenius 1)
  exact congrArg (fun f : B ⟶ B => hom f) he

private abbrev π {L : Type} [Field L] [Finite L] (C : AbelianScheme (Spec (.of L))) :=
  endToEnd0 C (fieldFrobenius C)

/-- Transfer a formula on one residue class of powers to rational polynomial evaluation. -/
private theorem block {U : AbelianScheme (Spec (.of K))}
    (F : (A ⟶ A) →+ (U ⟶ B)) (G : (B ⟶ B) →+ (U ⟶ B)) (i : ℕ)
    (h : ∀ n : ℕ, F ((fieldFrobenius A) ^ (Module.finrank k K * n + i)).asHom =
      G ((fieldFrobenius B) ^ n).asHom) (p : ℚ[X]) :
    extend F (aeval (π A) (p.comp (X ^ Module.finrank k K) * X ^ i)) =
      extend G (aeval (π B) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, add_mul, map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a =>
    rw [map_mul, aeval_comp, map_pow, aeval_X, aeval_monomial, aeval_monomial,
      map_pow, aeval_X, mul_assoc, ← pow_mul, ← pow_add, ← Algebra.smul_def,
      ← Algebra.smul_def, map_smul, map_smul, π, π, extend_pow, extend_pow, h]

private theorem decompose (d : ℕ) (hd : 0 < d) (p : ℚ[X]) :
    ∃ f : ℕ → ℚ[X], p = ∑ i ∈ Finset.range d, (f i).comp (X ^ d) * X ^ i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, rfl⟩ := hp
    obtain ⟨g, rfl⟩ := hq
    exact ⟨fun i => f i + g i, by simp only [add_comp, add_mul, Finset.sum_add_distrib]⟩
  | monomial n a =>
    refine ⟨fun i => if i = n % d then C a * X ^ (n / d) else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem (n % d) (Finset.mem_range.mpr (Nat.mod_lt n hd))]
    · simp only [↓reduceIte]
      rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_assoc,
        ← pow_add, Nat.div_add_mod n d, C_mul_X_pow_eq_monomial]
    · intro i _ hi
      simp only [hi, ↓reduceIte, Polynomial.zero_comp, zero_mul]

include hε in
private theorem annihilate (p : ℚ[X]) (hp : aeval (π B) p = 0) :
    aeval (π A) (p.comp (X ^ Module.finrank k K)) = 0 := by
  apply extend_injective (testA_injective ε hε)
  have he := block (testA ε) (Preadditive.leftComp B ε) 0 (fun n => by
    change proj ε (_ + 0) = ε ≫ _
    rw [proj_mul_add, proj_zero]) p
  rw [pow_zero, mul_one, hp, map_zero] at he
  exact he.trans (map_zero _).symm

omit [Finite K] in
private theorem extend_zero (B : AbelianScheme (Spec (.of K))) (x : End0 B) :
    extend (Preadditive.leftComp B (0 : B ⟶ B)) x = 0 := by
  have hz : Preadditive.leftComp B (0 : B ⟶ B) = 0 := by
    ext1 f
    change (0 : B ⟶ B) ≫ f = 0
    rw [Limits.zero_comp]
  rw [hz]
  change LinearMap.baseChange ℚ (0 : (B ⟶ B) →ₗ[ℤ] (B ⟶ B)) x.asHom = 0
  simp

include hε in
private theorem divide (p : ℚ[X]) (hp : aeval (π A) p = 0) :
    (minpoly ℚ (π B)).comp (X ^ Module.finrank k K) ∣ p := by
  obtain ⟨δ, hδ, hoff⟩ := section_exists ε hε
  let d := Module.finrank k K
  obtain ⟨f, hf⟩ := decompose d Module.finrank_pos p
  rw [hf]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  -- After the shift by `d - i` only the i-th summand contributes to this test.
  let F := (Preadditive.leftComp B δ).comp (testA ε)
  have eval (j : ℕ) (hj : j ∈ Finset.range d) :
      extend F (aeval (π A) (((f j).comp (X ^ d) * X ^ j) * X ^ (d - i))) =
        extend (Preadditive.leftComp B (if j = i then (fieldFrobenius B).asHom else 0))
          (aeval (π B) (f j)) := by
    rw [mul_assoc, ← pow_add, Nat.add_comm j]
    apply block
    intro n
    change δ ≫ proj ε (Module.finrank k K * n + (d - i + j)) =
      (if j = i then (fieldFrobenius B).asHom else 0) ≫ _
    rw [proj_mul_add, ← Category.assoc, shift_proj ε δ hδ hoff i j hi' (Finset.mem_range.mp hj)]
  have hz : extend F (aeval (π A) (p * X ^ (d - i))) = 0 := by
    rw [map_mul, hp, zero_mul, map_zero]
  rw [hf, Finset.sum_mul, map_sum, map_sum, Finset.sum_eq_single_of_mem i hi,
    eval i hi, ite_eq_left rfl] at hz
  · have hfi : aeval (π B) (f i) = 0 :=
      extend_injective (testB_injective B) (hz.trans (map_zero _).symm)
    obtain ⟨g, hg⟩ := minpoly.dvd ℚ (π B) hfi
    rw [hg, mul_comp, mul_assoc]
    exact dvd_mul_right _ _
  · intro j hj ne
    rw [eval j hj, ite_eq_right ne, extend_zero]

open AbelianVariety.FrobeniusWeil

private instance av {L : Type} [Field L] (C : AbelianScheme (Spec (.of L))) :
    IsAbelianVariety C.X :=
  (isAbelianVariety_iff_geometricallyConnected C.X).mpr
    ⟨C.proper, C.smooth, C.geometricallyConnected⟩

private theorem minpoly_compare {L : Type} [Field L] [Finite L] (C : AbelianScheme (Spec (.of L))) :
    minpoly ℚ (AbelianVariety.frobenius0 C.X) = minpoly ℚ (π C) := by
  rw [← minpoly.algHom_eq (end0ToAbelianScheme C.X) (end0ToAbelianScheme_injective C.X),
    end0ToAbelianScheme_frobenius0]
  rfl

private theorem integral {L : Type} [Field L] [Finite L] (C : AbelianScheme (Spec (.of L))) :
    _root_.IsIntegral ℚ (π C) :=
  isIntegral_rat_of_int (isIntegral_frobenius C.X)

include hε in
private theorem formula : minpoly ℚ (π A) = (minpoly ℚ (π B)).comp (X ^ Module.finrank k K) := by
  have h₁ := minpoly.dvd ℚ (π A) (annihilate ε hε _ (minpoly.aeval ℚ (π B)))
  have h₂ := divide ε hε _ (minpoly.aeval ℚ (π A))
  have hm := (minpoly.monic (integral B)).comp (monic_X_pow (Module.finrank k K))
    (by rw [natDegree_X_pow]; exact Module.finrank_pos.ne')
  exact eq_of_monic_of_dvd_of_natDegree_le hm (minpoly.monic (integral A)) h₂
    (natDegree_le_of_dvd h₁ hm.ne_zero)

end Langlands.AbelianScheme.WeilRestriction

namespace Langlands.AbelianVariety

open AbelianScheme.WeilRestriction

/-- Restricting scalars from a finite extension gives the Frobenius minimal polynomial
obtained by substitution of the extension-degree power. -/
theorem weilRestrictionFrobenius : WeilRestrictionFrobeniusStatement := by
  intro k K _ _ _ _ _ B _ _
  obtain ⟨A, ε, hε⟩ := AbelianScheme.finiteSeparableWeilRestriction k K
    inferInstance inferInstance (toAbelianScheme B)
  exact ⟨A.X, inferInstance, av A, (minpoly_compare A).trans ((formula ε hε).trans
    (congrArg (fun p : ℚ[X] => p.comp (X ^ Module.finrank k K))
      (minpoly_compare (toAbelianScheme B)).symm))⟩

end Langlands.AbelianVariety
