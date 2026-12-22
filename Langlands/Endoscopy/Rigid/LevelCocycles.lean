import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.Cohomology.Profinite.Comparison.TwoCocycles
import Langlands.Cohomology.Profinite.Cyclic.Profinite
import Langlands.GaloisCohomology.CompactSupport.TateModified.OrderTwo

/-! # The finite levels `u_{E/F,n}` as Galois modules and their `2`-cocycles -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open CategoryTheory ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section MulRep

variable {G : Type u} [Group G] (A : Type u) [CommGroup A] [MulDistribMulAction G A]

/-- A commutative group with a distributive action, written additively, as a representation of
`G` over the integers. -/
abbrev mulRep : Rep.{u} IntegerScalars.{u} G :=
  Rep.of (intRepOfMonoidEnd.{u} (MulDistribMulAction.toMonoidEnd G A))

variable {A}

theorem mulRep_ρ_apply (g : G) (x : Additive A) :
    (mulRep (G := G) A).ρ g x = Additive.ofMul (g • x.toMul) :=
  rfl

end MulRep

section Cocycles

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [CommGroup A] [MulDistribMulAction G A] [IsSmoothRep (mulRep (G := G) A)]

omit [Group G] [IsTopologicalGroup G] [IsSmoothRep (mulRep (G := G) A)] in
theorem continuous_fin_two_pair : Continuous fun v : Fin 2 → G => (v 0, v 1) :=
  (continuous_apply 0).prodMk (continuous_apply 1)

omit [Group G] [IsTopologicalGroup G] [IsSmoothRep (mulRep (G := G) A)] in
theorem continuous_pair_fin_two : Continuous fun p : G × G => (![p.1, p.2] : Fin 2 → G) :=
  continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

omit [IsTopologicalGroup G] [IsSmoothRep (mulRep (G := G) A)] in
/-- The multiplicative cocycle identity is Mathlib's additive one for `mulRep`. -/
theorem mem_cocycles₂_of_isTwoCocycle {c : G → G → A} (hc : IsTwoCocycle c) :
    (fun p : G × G => Additive.ofMul (c p.1 p.2)) ∈
      groupCohomology.cocycles₂ (mulRep (G := G) A) := by
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h j
  change Additive.ofMul (c (g * h) j * c g h) = Additive.ofMul (g • c h j * c g (h * j))
  rw [hc.2 g h j, mul_comm]

/-- The cocycle of the locally constant cochain model given by a locally constant multiplicative
`2`-cocycle. -/
def cocycleOfFun (c : G → G → A) (hc : IsTwoCocycle c) : cocycles (mulRep (G := G) A) 2 :=
  cocyclesOfCocycles₂ (mulRep (G := G) A) ⟨_, mem_cocycles₂_of_isTwoCocycle hc⟩
    ((hc.1.comp_continuous continuous_fin_two_pair).comp Additive.ofMul)

theorem cochainOf_cocycleOfFun (c : G → G → A) (hc : IsTwoCocycle c) :
    cochainOf (mulRep (G := G) A) (cocycleι _ 2 (cocycleOfFun c hc)) =
      fun v => Additive.ofMul (c (v 0) (v 1)) :=
  cochainOf_cocycleι_cocyclesOfCocycles₂ _ _ _

/-- A locally constant `2`-cocycle is a coboundary in the sense of `IsTwoCoboundary` exactly when
its class in the cochain model vanishes. -/
theorem isTwoCoboundary_iff (c : G → G → A) (hc : IsTwoCocycle c) :
    IsTwoCoboundary c ↔ cohomologyπ (mulRep (G := G) A) 2 (cocycleOfFun c hc) = 0 := by
  rw [cohomologyπ_two_eq_zero_iff, cochainOf_cocycleOfFun]
  constructor
  · rintro ⟨b, hb, hcb⟩
    refine ⟨fun g => (Additive.ofMul (b g) : Additive A), hb.comp _, fun g h => ?_⟩
    show (Additive.ofMul (c g h) : Additive A) =
      Additive.ofMul (g • b h) - Additive.ofMul (b (g * h)) + Additive.ofMul (b g)
    rw [hcb g h, ofMul_mul, ofMul_mul, ofMul_inv, ← sub_eq_add_neg]
  · rintro ⟨f, hf, hcf⟩
    let f' : G → Additive A := f
    refine ⟨fun g => Additive.toMul (f' g), hf.comp _, fun g h => ?_⟩
    have e : (Additive.ofMul (c g h) : Additive A) =
        (mulRep (G := G) A).ρ g (f' h) - f' (g * h) + f' g := hcf g h
    rw [mulRep_ρ_apply] at e
    show c g h = g • Additive.toMul (f' h) * (Additive.toMul (f' (g * h)))⁻¹ *
      Additive.toMul (f' g)
    apply Additive.ofMul.injective
    rw [e, ofMul_mul, ofMul_mul, ofMul_inv, ofMul_toMul, ofMul_toMul, ← sub_eq_add_neg]

/-- The multiplicative function of a cocycle of the cochain model is a locally constant
multiplicative `2`-cocycle. -/
theorem isTwoCocycle_cochainOf (z : cocycles (mulRep (G := G) A) 2) :
    IsTwoCocycle fun g h =>
      Additive.toMul (α := A) (cochainOf (mulRep (G := G) A) (cocycleι _ 2 z) ![g, h]) := by
  refine ⟨((isLocallyConstant_cochainOf _).comp_continuous continuous_pair_fin_two).comp _,
    fun g h j => ?_⟩
  have e := OrderTwo.cocycle_two (mulRep (G := G) A) z g h j
  set w := cochainOf (mulRep (G := G) A) (cocycleι _ 2 z)
  have e' : (mulRep (G := G) A).ρ g (w ![h, j]) + w ![g, h * j] = w ![g, h] + w ![g * h, j] := by
    rw [← sub_eq_zero, ← e]
    abel
  exact congrArg Additive.toMul e'

theorem cocycleOfFun_cochainOf (z : cocycles (mulRep (G := G) A) 2) :
    cocycleOfFun (fun g h =>
      Additive.toMul (α := A) (cochainOf (mulRep (G := G) A) (cocycleι _ 2 z) ![g, h]))
      (isTwoCocycle_cochainOf z) = z := by
  apply cocycles_ext
  rw [cochainOf_cocycleOfFun]
  funext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  rfl

end Cocycles

section Map

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A B : Type u} [CommGroup A] [MulDistribMulAction G A] [CommGroup B] [MulDistribMulAction G B]

/-- A finite discrete module whose orbit maps are locally constant is smooth. -/
theorem isSmoothRep_mulRep_of_isLocallyConstant
    (hA : ∀ a : A, IsLocallyConstant fun σ : G => σ • a) : IsSmoothRep (mulRep (G := G) A) :=
  IsSmoothRep.of_isOpen_stabilizer _ fun x => by
    have h := (hA (Additive.toMul (α := A) x)).isOpen_fiber (Additive.toMul (α := A) x)
    convert h using 1
    ext σ
    change Additive.ofMul (σ • Additive.toMul (α := A) x) = x ↔
      σ • Additive.toMul (α := A) x = Additive.toMul (α := A) x
    exact ⟨fun e => congrArg Additive.toMul e, fun e => congrArg Additive.ofMul e⟩

/-- The push-forward of a `2`-cocycle along an equivariant homomorphism is a `2`-cocycle. -/
theorem IsTwoCocycle.map {c : G → G → A} (hc : IsTwoCocycle c) (χ : A →* B)
    (hχ : ∀ (g : G) (a : A), χ (g • a) = g • χ a) : IsTwoCocycle fun g h => χ (c g h) := by
  refine ⟨hc.1.comp χ, fun g h j => ?_⟩
  rw [← hχ, ← map_mul, ← map_mul, hc.2]

/-- The push-forward of a `2`-coboundary along an equivariant homomorphism is a
`2`-coboundary. -/
theorem IsTwoCoboundary.map {c : G → G → A} (hc : IsTwoCoboundary c) (χ : A →* B)
    (hχ : ∀ (g : G) (a : A), χ (g • a) = g • χ a) : IsTwoCoboundary fun g h => χ (c g h) := by
  obtain ⟨b, hb, hcb⟩ := hc
  refine ⟨fun g => χ (b g), hb.comp χ, fun g h => ?_⟩
  show χ (c g h) = g • χ (b h) * (χ (b (g * h)))⁻¹ * χ (b g)
  rw [hcb, map_mul, map_mul, map_inv, hχ]

end Map

section Units

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

theorem unitsModule_eq_mulRep : unitsModule F K = mulRep (G := K ≃ₐ[F] K) Kˣ :=
  rfl

instance isSmoothRep_mulRep_units [Algebra.IsIntegral F K] :
    IsSmoothRep (mulRep (G := K ≃ₐ[F] K) Kˣ) :=
  inferInstanceAs (IsSmoothRep (unitsModule F K))

variable [IsGalois F K]

/-- For a locally constant `2`-cocycle `f`, `HasInvariant inv f q` says that the class of `f`
has invariant `q`. -/
theorem hasInvariant_iff (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hf : IsTwoCocycle f) (q : RationalModIntegers) :
    HasInvariant inv f q ↔
      inv (cohomologyπ (mulRep (G := K ≃ₐ[F] K) Kˣ) 2 (cocycleOfFun f hf)) = q := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have e : cocycleOfFun f hf = c := by
      apply cocycles_ext
      rw [cochainOf_cocycleOfFun]
      exact hc.symm
    rw [e]
    rfl
  · intro h
    refine ⟨cocycleOfFun (A := Kˣ) f hf, ?_, h⟩
    exact cochainOf_cocycleOfFun f hf

omit [IsGalois F K] in
/-- A local invariant vanishes on the zero class. -/
theorem IsLocalInvariant.map_zero [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (h : IsLocalInvariant F K inv) :
    inv 0 = 0 := by
  cases h with
  | nonarchimedean v t hF h0 => exact _root_.map_zero _
  | archimedean hF => simp

/-- A locally constant `2`-coboundary has invariant `0`. -/
theorem hasInvariant_zero_of_isTwoCoboundary [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hf : IsTwoCocycle f) (hcb : IsTwoCoboundary f) :
    HasInvariant inv f 0 := by
  rw [hasInvariant_iff inv hf, (isTwoCoboundary_iff f hf).1 hcb]
  exact hinv.map_zero

/-- The constant cocycle `1` has invariant `0`. -/
theorem hasInvariant_one [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv) :
    HasInvariant inv (fun _ _ => 1) 0 :=
  hasInvariant_zero_of_isTwoCoboundary hinv
    ⟨IsLocallyConstant.const 1, fun _ _ _ => by simp⟩
    ⟨fun _ => 1, IsLocallyConstant.const 1, fun _ _ => by simp⟩

end Units

section Level

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The Galois module `u_{E/F,n}(K)`, written additively. -/
abbrev levelRep (i : Level F K) : Rep.{u} IntegerScalars.{u} (K ≃ₐ[F] K) :=
  mulRep (G := K ≃ₐ[F] K) (LevelU i)

theorem levelRAction_eq_self_of_mem {i : Level F K} (f : levelR i) {σ : K ≃ₐ[F] K}
    (hσ : σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)))
    (hfix : ∀ x, σ ((f.1 x : Kˣ) : K) = (f.1 x : K)) : levelRAction i σ f = f := by
  apply Subtype.ext
  funext x
  change Units.map (σ : K →* K) (f.1 (σ⁻¹ • x)) = f.1 x
  have hx : σ⁻¹ • x = x := by
    induction x using QuotientGroup.induction_on with
    | H τ =>
      change ((σ⁻¹ * τ : K ≃ₐ[F] K) : i.Quot) = τ
      rw [QuotientGroup.eq]
      have h := Subgroup.Normal.conj_mem inferInstance σ hσ τ⁻¹
      simpa [mul_assoc] using h
  rw [hx]
  exact Units.ext (hfix x)

variable [IsGalois F K]

instance isSmoothRep_levelRep (i : Level F K) : IsSmoothRep (levelRep i) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (Additive.toMul (α := LevelU i) v)
  let S : Subgroup (K ≃ₐ[F] K) := (i.subgroup : Subgroup (K ≃ₐ[F] K)) ⊓
    ⨅ x : i.Quot, (unitOpenStabilizer F K (f.1 x) : Subgroup (K ≃ₐ[F] K))
  have hS : IsOpen (S : Set (K ≃ₐ[F] K)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact i.subgroup.isOpen.inter
      (isOpen_iInter_of_finite fun x => (unitOpenStabilizer F K (f.1 x)).isOpen)
  refine ⟨⟨S, hS⟩, fun σ => ?_⟩
  have hσ : (σ : K ≃ₐ[F] K) ∈ S := σ.2
  rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hσ
  change Additive.ofMul ((σ : K ≃ₐ[F] K) • Additive.toMul (α := LevelU i) v) = v
  rw [← hf]
  change Additive.ofMul (QuotientGroup.mk (levelRAction i σ f) : LevelU i) = v
  rw [levelRAction_eq_self_of_mem f hσ.1 fun x => hσ.2 x, hf]
  rfl

theorem finite_levelR (i : Level F K) : Finite (levelR i) := by
  refine Finite.of_injective (β := i.Quot → rootsOfUnity (i.order : ℕ) K)
    (fun f x => ⟨f.1 x, (mem_rootsOfUnity _ _).2 (f.2 x)⟩) fun f g h => ?_
  apply Subtype.ext
  funext x
  exact congrArg Subtype.val (congrFun h x)

instance finite_levelU (i : Level F K) : Finite (LevelU i) :=
  have := finite_levelR i
  inferInstance

instance finite_levelRep (i : Level F K) : Finite (levelRep i) :=
  inferInstanceAs (Finite (Additive (LevelU i)))

/-- The characters `a · N_{E/F}` are Galois equivariant. -/
theorem levelCharacter_smul (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (σ : K ≃ₐ[F] K) (x : LevelU i) :
    levelCharacter i a ha (σ • x) = σ • levelCharacter i a ha x := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    change ∏ x : i.Quot, (Units.map (σ : K →* K) (f.1 (σ⁻¹ • x))) ^ a =
      Units.map (σ : K →* K) (∏ x : i.Quot, f.1 x ^ a)
    rw [map_prod]
    simp_rw [map_pow]
    exact Equiv.prod_comp (MulAction.toPerm σ⁻¹ : Equiv.Perm i.Quot)
      (fun x => (Units.map (σ : K →* K) (f.1 x)) ^ a)

example : unitsModule F K = mulRep (G := K ≃ₐ[F] K) Kˣ := rfl

end Level

end Langlands.Endoscopy.Rigid
