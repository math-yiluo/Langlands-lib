import Langlands.Endoscopy.Rigid.RigidH1FiniteReductionStatement
import Langlands.Endoscopy.Rigid.InnerTwistStatement
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness

/-! # Kaletha's Lemma 3.4 from Borel–Serre for inner forms -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit

universe u v

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section Levels

/-- A common refinement `(EE'/F, nm)` of two levels. -/
def Level.join (i j : Level F K) : Level F K :=
  ⟨i.subgroup ⊓ j.subgroup, i.order * j.order⟩

omit [IsGalois F K] in
theorem Level.le_join_left (i j : Level F K) : i ≤ Level.join i j :=
  ⟨fun _ hx => hx.1, ⟨j.order, PNat.mul_coe _ _⟩⟩

omit [IsGalois F K] in
theorem Level.le_join_right (i j : Level F K) : j ≤ Level.join i j :=
  ⟨fun _ hx => hx.2, ⟨i.order, by
    change ((i.order * j.order : ℕ+) : ℕ) = (j.order : ℕ) * i.order
    rw [PNat.mul_coe, mul_comm]⟩⟩

omit [IsGalois F K] in
theorem Level.le_trans {i j k : Level F K} (h₁ : i ≤ j) (h₂ : j ≤ k) : i ≤ k :=
  ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

omit [IsGalois F K] in
/-- Finitely many levels have a common refinement. -/
theorem Level.exists_ge {ι : Type*} (s : Finset ι) (f : ι → Level F K) :
    ∃ j : Level F K, ∀ x ∈ s, f x ≤ j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Level.base, fun _ hx => by simp at hx⟩
  | insert a s _ ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨Level.join (f a) j, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Level.le_join_left _ _
    · exact Level.le_trans (hj x hx) (Level.le_join_right _ _)

end Levels

section Single

attribute [local instance] Classical.propDecidable

variable (i : Level F K)

/-- The element of `R_{E/F}[n](K)` with value `c` at `a` and `1` elsewhere. -/
def levelSingle (a : i.Quot) (c : Kˣ) (hc : c ^ (i.order : ℕ) = 1) : levelR i :=
  ⟨(Pi.mulSingle a c : i.Quot → Kˣ), fun x => by
    rw [Pi.mulSingle_apply]
    split_ifs
    · exact hc
    · exact one_pow _⟩

omit [IsGalois F K] in
theorem levelRAction_levelSingle (σ : K ≃ₐ[F] K) (a : i.Quot) (c : Kˣ)
    (hc : c ^ (i.order : ℕ) = 1) :
    levelRAction i σ (levelSingle i a c hc) =
      levelSingle i (σ • a) (Units.map (σ : K →* K) c) (by rw [← map_pow, hc, map_one]) := by
  apply Subtype.ext
  funext x
  change Units.map (σ : K →* K) ((Pi.mulSingle a c : i.Quot → Kˣ) (σ⁻¹ • x)) =
    (Pi.mulSingle (σ • a) (Units.map (σ : K →* K) c) : i.Quot → Kˣ) x
  rw [Pi.mulSingle_apply, Pi.mulSingle_apply]
  by_cases hx : x = σ • a
  · rw [ite_eq_left (by rw [hx, inv_smul_smul]), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (by rw [← h, smul_inv_smul])), ite_eq_right hx, map_one]

theorem prod_levelSingle (f : levelR i) :
    ∏ a, levelSingle i a (f.val a) (f.property a) = f := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_finsetProd]
  exact Finset.univ_prod_mulSingle (f.val : i.Quot → Kˣ)

/-- `c ↦ levelSingle i a c` on `μ_n(K)`. -/
def levelSingleHom (a : i.Quot) : rootsOfUnity (i.order : ℕ) K →* levelR i where
  toFun c := levelSingle i a c ((mem_rootsOfUnity _ _).mp c.property)
  map_one' := Subtype.ext (by
    change (Pi.mulSingle a ((1 : rootsOfUnity (i.order : ℕ) K) : Kˣ) : i.Quot → Kˣ) = 1
    exact Pi.mulSingle_one a)
  map_mul' c d := Subtype.ext (by
    change (Pi.mulSingle a ((c * d : rootsOfUnity (i.order : ℕ) K) : Kˣ) : i.Quot → Kˣ) =
      Pi.mulSingle a (c : Kˣ) * Pi.mulSingle a (d : Kˣ)
    exact Pi.mulSingle_mul (f := fun _ : i.Quot => Kˣ) a (c : Kˣ) (d : Kˣ))

variable {i} {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G]

/-- Two Galois-equivariant homomorphisms `R_{E/F}[n](K) → G` agreeing at `δ₁(ζ)` for a
generator `ζ` of `μ_n(K)` are equal. -/
theorem levelR_hom_ext {ζ : rootsOfUnity (i.order : ℕ) K} (hζ : ∀ c, c ∈ Subgroup.zpowers ζ)
    {χ χ' : levelR i →* G} (hχ : ∀ σ f, χ (levelRAction i σ f) = σ • χ f)
    (hχ' : ∀ σ f, χ' (levelRAction i σ f) = σ • χ' f)
    (h : χ (levelSingleHom i 1 ζ) = χ' (levelSingleHom i 1 ζ)) : χ = χ' := by
  have h1 : ∀ c, levelSingleHom i 1 c ∈ MonoidHom.eqLocus χ χ' := by
    have : Subgroup.zpowers ζ ≤ (MonoidHom.eqLocus χ χ').comap (levelSingleHom i 1) :=
      (Subgroup.zpowers_le).mpr h
    exact fun c => this (hζ c)
  have h2 : ∀ a c hc, levelSingle i a c hc ∈ MonoidHom.eqLocus χ χ' := by
    intro a c hc
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
    have hc' : Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) c ∈ rootsOfUnity (i.order : ℕ) K := by
      rw [mem_rootsOfUnity, ← map_pow, hc, map_one]
    have key : levelSingle i (σ : i.Quot) c hc =
        levelRAction i σ (levelSingleHom i 1 ⟨_, hc'⟩) := by
      rw [show levelSingleHom i 1 ⟨_, hc'⟩ = levelSingle i 1 _ ((mem_rootsOfUnity _ _).mp hc')
        from rfl, levelRAction_levelSingle]
      apply Subtype.ext
      change (Pi.mulSingle _ _ : i.Quot → Kˣ) = Pi.mulSingle _ _
      congr 1
      ext
      change c.val = σ (σ⁻¹ c.val)
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have h3 := h1 ⟨_, hc'⟩
    rw [key]
    change χ _ = χ' _
    rw [hχ, hχ']
    exact congrArg (σ • ·) h3
  refine MonoidHom.ext fun f => ?_
  have : f ∈ MonoidHom.eqLocus χ χ' := by
    rw [← prod_levelSingle i f]
    exact Subgroup.prod_mem _ fun a _ => h2 a _ _
  exact this

/-- Two Galois-equivariant homomorphisms `u_{E/F,n}(K) → G` agreeing at the class of `δ₁(ζ)`
for a generator `ζ` of `μ_n(K)` are equal. -/
theorem levelU_hom_ext {ζ : rootsOfUnity (i.order : ℕ) K} (hζ : ∀ c, c ∈ Subgroup.zpowers ζ)
    {ψ ψ' : LevelU i →* G} (hψ : ∀ (σ : K ≃ₐ[F] K) x, ψ (σ • x) = σ • ψ x)
    (hψ' : ∀ (σ : K ≃ₐ[F] K) x, ψ' (σ • x) = σ • ψ' x)
    (h : ψ (QuotientGroup.mk (levelSingleHom i 1 ζ)) =
      ψ' (QuotientGroup.mk (levelSingleHom i 1 ζ))) : ψ = ψ' :=
  QuotientGroup.monoidHom_ext _
    (levelR_hom_ext hζ (fun σ f => hψ σ (QuotientGroup.mk f))
      (fun σ f => hψ' σ (QuotientGroup.mk f)) h)

end Single

section InvariantHom

variable {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] {Z : Subgroup G}

/-- Kaletha, proof of Lemma 3.4: `Hom(u, Z)^Γ` is finite for finite `Z`, given that the
projections `u → u_{E/F,n}` are surjective on `K`-points. -/
theorem finite_invariantHom (hsurj : ∀ i : Level F K, Function.Surjective (levelProj i))
    [Finite Z] : Finite (InvariantHom F K Z) := by
  classical
  by_contra hfin
  have : Infinite (InvariantHom F K Z) := not_finite_iff_infinite.mp hfin
  have : Fintype Z := Fintype.ofFinite Z
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (InvariantHom F K Z) (Fintype.card Z + 1)
  choose lev ψ hψ using fun φ : InvariantHom F K Z => φ.property.1
  obtain ⟨j, hj⟩ := Level.exists_ge s lev
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := rootsOfUnity (j.order : ℕ) K)
  obtain ⟨x₀, hx₀⟩ := hsurj j (QuotientGroup.mk (levelSingleHom j 1 ζ))
  have hfac : ∀ φ ∈ s, ∃ ψj : LevelU j →* G, φ.val = ψj.comp (levelProj j) := by
    intro φ hφ
    refine ⟨(ψ φ).comp (transitionU (hj φ hφ)), ?_⟩
    rw [hψ φ]
    refine MonoidHom.ext fun x => ?_
    exact congrArg (ψ φ) (x.property _ _ (hj φ hφ)).symm
  have heq : ∀ φ : InvariantHom F K Z, ∀ ψj : LevelU j →* G, φ.val = ψj.comp (levelProj j) →
      ∀ (σ : K ≃ₐ[F] K) y, ψj (σ • y) = σ • ψj y := by
    intro φ ψj hφ σ y
    obtain ⟨x, rfl⟩ := hsurj j y
    have h := φ.property.2.2 σ x
    rw [hφ] at h
    exact h
  have hinj : Set.InjOn (fun φ : InvariantHom F K Z => (⟨φ.val x₀, φ.property.2.1 x₀⟩ : Z)) s := by
    intro φ hφ φ' hφ' h
    obtain ⟨ψ₁, h₁⟩ := hfac φ hφ
    obtain ⟨ψ₂, h₂⟩ := hfac φ' hφ'
    have hval : φ.val x₀ = φ'.val x₀ := congrArg Subtype.val h
    rw [h₁, h₂] at hval
    have h12 : ψ₁ = ψ₂ := levelU_hom_ext hζ (heq φ ψ₁ h₁) (heq φ' ψ₂ h₂) (by
      rw [← hx₀]
      exact hval)
    exact Subtype.ext (by rw [h₁, h₂, h12])
  have hcard := Finset.card_le_card_of_injOn _ (by intro φ _; exact Finset.mem_univ _) hinj
  rw [hs, Finset.card_univ] at hcard
  omega

end InvariantHom

section Fibre

variable (W : UExtension F K) {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G]
  {Z : Subgroup G}

theorem UExtension.eq_incl_mul_of_proj_eq {v w : W.carrier} (h : W.proj v = W.proj w) :
    ∃ y : U F K, v = W.incl y * w := by
  have hker : v * w⁻¹ ∈ W.incl.range := by
    rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨y, hy⟩ := hker
  exact ⟨y, by rw [hy, inv_mul_cancel_right]⟩

theorem rigidCocycle_incl_mul (z : RigidCocycle W G Z) (y : U F K) (w : W.carrier) :
    z.val.val (W.incl y * w) = restrictCocycle W z y * z.val.val w := by
  rw [z.val.property, W.smul_def, W.proj_incl, one_smul]
  rfl

/-- A function on `Γ` is locally constant when its pullback to `W` is: `W → Γ` is a quotient
map, being a continuous surjection from a compact space onto a Hausdorff space. -/
theorem UExtension.isLocallyConstant_of_comp_proj {X : Type*} {g : (K ≃ₐ[F] K) → X}
    (h : IsLocallyConstant (g ∘ W.proj)) : IsLocallyConstant g := fun s =>
  (Topology.IsQuotientMap.of_surjective_continuous W.surjective_proj
    W.continuous_proj).isOpen_preimage.mp (h s)

variable (hZ : Z ≤ Subgroup.center G) (hZσ : ∀ (σ : K ≃ₐ[F] K) (g : G), g ∈ Z → σ • g ∈ Z)

include hZ in
theorem rigidCocycle_eq_mul_of_proj_eq (z : RigidCocycle W G Z) {v w : W.carrier}
    (h : W.proj v = W.proj w) : ∃ e ∈ Z, z.val.val v = z.val.val w * e := by
  obtain ⟨y, rfl⟩ := W.eq_incl_mul_of_proj_eq h
  refine ⟨restrictCocycle W z y, restrictCocycle_mem W z y, ?_⟩
  rw [rigidCocycle_incl_mul]
  exact (Subgroup.mem_center_iff.mp (hZ (restrictCocycle_mem W z y)) _).symm

/-- The class of `z₀(w)` modulo `Z`, as a function of the image of `w` in `Γ`. -/
def twistClass (z₀ : RigidCocycle W G Z) (σ : K ≃ₐ[F] K) : G ⧸ Z :=
  QuotientGroup.mk (z₀.val.val (Function.surjInv W.surjective_proj σ))

include hZ in
theorem twistClass_proj (z₀ : RigidCocycle W G Z) (w : W.carrier) :
    twistClass W z₀ (W.proj w) = QuotientGroup.mk (z₀.val.val w) := by
  obtain ⟨e, he, h⟩ := rigidCocycle_eq_mul_of_proj_eq W hZ z₀
    (Function.surjInv_eq W.surjective_proj (W.proj w))
  rw [twistClass, h, QuotientGroup.mk_mul_of_mem _ he]

/-- A locally constant `c : Γ → G` congruent to `z₀` modulo `Z`: `c(σ) ≡ z₀(w)` for every `w`
over `σ`. -/
def twistLift (z₀ : RigidCocycle W G Z) (σ : K ≃ₐ[F] K) : G :=
  (twistClass W z₀ σ).out

include hZ in
theorem twistLift_proj (z₀ : RigidCocycle W G Z) (w : W.carrier) :
    ∃ e ∈ Z, twistLift W z₀ (W.proj w) = z₀.val.val w * e := by
  obtain ⟨e, he⟩ := QuotientGroup.mk_out_eq_mul Z (z₀.val.val w)
  refine ⟨e, e.property, ?_⟩
  rw [twistLift, twistClass_proj W hZ, he]

include hZ in
theorem isLocallyConstant_twistLift (z₀ : RigidCocycle W G Z) :
    IsLocallyConstant (twistLift W z₀) := by
  have h : IsLocallyConstant (twistClass W z₀) := by
    refine W.isLocallyConstant_of_comp_proj ?_
    have : twistClass W z₀ ∘ W.proj = (QuotientGroup.mk : G → G ⧸ Z) ∘ z₀.val.val :=
      funext fun w => twistClass_proj W hZ z₀ w
    rw [this]
    exact z₀.property.1.comp _
  exact h.comp _

include hZ hZσ in
theorem twistLift_defect (z₀ : RigidCocycle W G Z) (σ τ : K ≃ₐ[F] K) :
    (twistLift W z₀ (σ * τ))⁻¹ * (twistLift W z₀ σ * σ • twistLift W z₀ τ) ∈ Z := by
  obtain ⟨v, rfl⟩ := W.surjective_proj σ
  obtain ⟨w, rfl⟩ := W.surjective_proj τ
  obtain ⟨e₁, he₁, h₁⟩ := twistLift_proj W hZ z₀ (v * w)
  obtain ⟨e₂, he₂, h₂⟩ := twistLift_proj W hZ z₀ v
  obtain ⟨e₃, he₃, h₃⟩ := twistLift_proj W hZ z₀ w
  rw [← map_mul, h₁, h₂, h₃, z₀.val.property, W.smul_def, smul_mul']
  have hc : W.proj v • z₀.val.val w * e₂ = e₂ * W.proj v • z₀.val.val w :=
    Subgroup.mem_center_iff.mp (hZ he₂) _
  have : (z₀.val.val v * W.proj v • z₀.val.val w * e₁)⁻¹ *
      (z₀.val.val v * e₂ * (W.proj v • z₀.val.val w * W.proj v • e₃)) =
      e₁⁻¹ * e₂ * W.proj v • e₃ := by
    calc _ = e₁⁻¹ * (W.proj v • z₀.val.val w)⁻¹ * (e₂ * W.proj v • z₀.val.val w) *
          W.proj v • e₃ := by group
      _ = e₁⁻¹ * e₂ * W.proj v • e₃ := by rw [← hc]; group
  rw [this]
  exact Z.mul_mem (Z.mul_mem (Z.inv_mem he₁) he₂) (hZσ _ _ he₃)

include hZ in
theorem twistLift_conj (z₀ : RigidCocycle W G Z) (w : W.carrier) (x : G) :
    twistLift W z₀ (W.proj w) * x * (twistLift W z₀ (W.proj w))⁻¹ =
      z₀.val.val w * x * (z₀.val.val w)⁻¹ := by
  obtain ⟨e, he, h⟩ := twistLift_proj W hZ z₀ w
  have hc : x * e = e * x := Subgroup.mem_center_iff.mp (hZ he) x
  rw [h]
  calc _ = z₀.val.val w * (e * x) * e⁻¹ * (z₀.val.val w)⁻¹ := by group
    _ = _ := by rw [← hc]; group

/-- The difference `w ↦ z(w) z₀(w)⁻¹` of two rigid cocycles. -/
def cocycleDiff (z z₀ : RigidCocycle W G Z) (w : W.carrier) : G :=
  z.val.val w * (z₀.val.val w)⁻¹

/-- The difference of two rigid cocycles, as a function on `Γ`. -/
def galoisDiff (z z₀ : RigidCocycle W G Z) (σ : K ≃ₐ[F] K) : G :=
  cocycleDiff W z z₀ (Function.surjInv W.surjective_proj σ)

include hZ in
theorem cocycleDiff_incl_mul {z z₀ : RigidCocycle W G Z}
    (hr : restrictCocycle W z = restrictCocycle W z₀) (y : U F K) (w : W.carrier) :
    cocycleDiff W z z₀ (W.incl y * w) = cocycleDiff W z z₀ w := by
  have hc : z.val.val w * (z₀.val.val w)⁻¹ * restrictCocycle W z y =
      restrictCocycle W z y * (z.val.val w * (z₀.val.val w)⁻¹) :=
    Subgroup.mem_center_iff.mp (hZ (restrictCocycle_mem W z y)) _
  rw [cocycleDiff, cocycleDiff, rigidCocycle_incl_mul, rigidCocycle_incl_mul, ← hr]
  calc _ = restrictCocycle W z y * (z.val.val w * (z₀.val.val w)⁻¹) *
        (restrictCocycle W z y)⁻¹ := by group
    _ = _ := by rw [← hc]; group

include hZ in
theorem galoisDiff_proj {z z₀ : RigidCocycle W G Z}
    (hr : restrictCocycle W z = restrictCocycle W z₀) (w : W.carrier) :
    galoisDiff W z z₀ (W.proj w) = cocycleDiff W z z₀ w := by
  obtain ⟨y, hy⟩ := W.eq_incl_mul_of_proj_eq
    (Function.surjInv_eq W.surjective_proj (W.proj w))
  rw [galoisDiff, hy, cocycleDiff_incl_mul W hZ hr]

include hZ in
theorem cocycleDiff_mul (z z₀ : RigidCocycle W G Z) (v w : W.carrier) :
    cocycleDiff W z z₀ (v * w) = cocycleDiff W z z₀ v *
      (twistLift W z₀ (W.proj v) * W.proj v • cocycleDiff W z z₀ w *
        (twistLift W z₀ (W.proj v))⁻¹) := by
  rw [twistLift_conj W hZ, cocycleDiff, cocycleDiff, cocycleDiff, z.val.property,
    z₀.val.property, W.smul_def, W.smul_def, smul_mul', smul_inv']
  group

include hZ in
theorem galoisDiff_cocycle {z z₀ : RigidCocycle W G Z}
    (hr : restrictCocycle W z = restrictCocycle W z₀) (σ τ : K ≃ₐ[F] K) :
    galoisDiff W z z₀ (σ * τ) = galoisDiff W z z₀ σ *
      (twistLift W z₀ σ * σ • galoisDiff W z z₀ τ * (twistLift W z₀ σ)⁻¹) := by
  obtain ⟨v, rfl⟩ := W.surjective_proj σ
  obtain ⟨w, rfl⟩ := W.surjective_proj τ
  rw [← map_mul, galoisDiff_proj W hZ hr, galoisDiff_proj W hZ hr, galoisDiff_proj W hZ hr,
    cocycleDiff_mul W hZ]

include hZ in
theorem isLocallyConstant_galoisDiff {z z₀ : RigidCocycle W G Z}
    (hr : restrictCocycle W z = restrictCocycle W z₀) :
    IsLocallyConstant (galoisDiff W z z₀) := by
  refine W.isLocallyConstant_of_comp_proj ?_
  have : galoisDiff W z z₀ ∘ W.proj = cocycleDiff W z z₀ :=
    funext fun w => galoisDiff_proj W hZ hr w
  rw [this]
  exact IsLocallyConstant.comp₂ z.property.1 z₀.property.1 fun a b => a * b⁻¹

include hZ in
/-- Two rigid cocycles with the same restriction as `z₀` whose differences with `z₀` are
cohomologous to the same function for the twisted action are cohomologous. -/
theorem rigidSetoid_of_galoisDiff {z z' z₀ : RigidCocycle W G Z}
    (hr : restrictCocycle W z = restrictCocycle W z₀)
    (hr' : restrictCocycle W z' = restrictCocycle W z₀) (r : (K ≃ₐ[F] K) → G) (g g' : G)
    (hg : ∀ σ, galoisDiff W z z₀ σ =
      g⁻¹ * r σ * (twistLift W z₀ σ * σ • g * (twistLift W z₀ σ)⁻¹))
    (hg' : ∀ σ, galoisDiff W z' z₀ σ =
      g'⁻¹ * r σ * (twistLift W z₀ σ * σ • g' * (twistLift W z₀ σ)⁻¹)) :
    rigidSetoid W G Z z z' := by
  refine ⟨g⁻¹ * g', fun w => ?_⟩
  have h₁ := hg (W.proj w)
  have h₂ := hg' (W.proj w)
  rw [galoisDiff_proj W hZ hr, twistLift_conj W hZ, cocycleDiff] at h₁
  rw [galoisDiff_proj W hZ hr', twistLift_conj W hZ, cocycleDiff] at h₂
  have e₁ : z.val.val w = g⁻¹ * r (W.proj w) * z₀.val.val w * W.proj w • g := by
    calc z.val.val w = z.val.val w * (z₀.val.val w)⁻¹ * z₀.val.val w := by group
      _ = _ := by rw [h₁]; group
  have e₂ : z'.val.val w = g'⁻¹ * r (W.proj w) * z₀.val.val w * W.proj w • g' := by
    calc z'.val.val w = z'.val.val w * (z₀.val.val w)⁻¹ * z₀.val.val w := by group
      _ = _ := by rw [h₂]; group
  rw [W.smul_def, e₁, e₂, smul_mul', smul_inv']
  group

include hZ hZσ in
/-- Finiteness of `H¹(u → W, Z → G)` from the surjectivity of the projections `u → u_{E/F,n}`
and the finiteness of the cohomology of the twisted Galois actions `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`
(Kaletha, proof of Lemma 3.4). -/
theorem finite_rigidH1_of_twisted [Finite Z]
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj i))
    (hBS : ∀ c : (K ≃ₐ[F] K) → G, IsLocallyConstant c →
      (∀ σ τ, (c (σ * τ))⁻¹ * (c σ * σ • c τ) ∈ Z) →
      ∃ (n : ℕ) (r : Fin n → (K ≃ₐ[F] K) → G), ∀ b : (K ≃ₐ[F] K) → G, IsLocallyConstant b →
        (∀ σ τ, b (σ * τ) = b σ * (c σ * σ • b τ * (c σ)⁻¹)) →
        ∃ (i : Fin n) (g : G), ∀ σ, b σ = g⁻¹ * r i σ * (c σ * σ • g * (c σ)⁻¹)) :
    Finite (RigidH1 W G Z) := by
  have : Finite (InvariantHom F K Z) := finite_invariantHom hsurj
  have hres : ∀ x : RigidH1 W G Z,
      restrictCocycle W (Quotient.out x) = (restriction W hZ hZσ x).val := by
    intro x
    conv_rhs => rw [← Quotient.out_eq x]
    rfl
  have hfib : ∀ φ : InvariantHom F K Z,
      Finite {x : RigidH1 W G Z // restriction W hZ hZσ x = φ} := by
    intro φ
    rcases isEmpty_or_nonempty {x : RigidH1 W G Z // restriction W hZ hZσ x = φ} with hE | hne
    · infer_instance
    obtain ⟨⟨x₀, hx₀⟩⟩ := hne
    obtain ⟨n, r, hr⟩ := hBS (twistLift W (Quotient.out x₀))
      (isLocallyConstant_twistLift W hZ _) (twistLift_defect W hZ hZσ _)
    have hrx : ∀ x : {x : RigidH1 W G Z // restriction W hZ hZσ x = φ},
        restrictCocycle W (Quotient.out x.val) = restrictCocycle W (Quotient.out x₀) := by
      intro x
      rw [hres, hres, x.property, hx₀]
    have key : ∀ x : {x : RigidH1 W G Z // restriction W hZ hZσ x = φ},
        ∃ (i : Fin n) (g : G), ∀ σ, galoisDiff W (Quotient.out x.val) (Quotient.out x₀) σ =
          g⁻¹ * r i σ * (twistLift W (Quotient.out x₀) σ * σ • g *
            (twistLift W (Quotient.out x₀) σ)⁻¹) := fun x =>
      hr _ (isLocallyConstant_galoisDiff W hZ (hrx x)) (galoisDiff_cocycle W hZ (hrx x))
    choose idx g hg using key
    refine Finite.of_injective idx fun x x' h => Subtype.ext ?_
    rw [← Quotient.out_eq x.val, ← Quotient.out_eq x'.val]
    refine Quotient.sound ?_
    have h' := hg x'
    rw [← h] at h'
    exact rigidSetoid_of_galoisDiff W hZ (hrx x) (hrx x') (r (idx x)) (g x) (g x') (hg x) h'
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (restriction W hZ hZσ))

end Fibre

section Scheme

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

/-- Kaletha 2016, Lemma 3.4, from Borel–Serre for inner forms and the surjectivity of the
projections `u → u_{E/F,n}` on `K`-points. -/
theorem rigidH1Finite_of_levelProjSurjective (hL : LevelProjSurjectiveStatement.{u}) :
    RigidH1FiniteReductionStatement.{u} := by
  intro hBS F K _ _ _ _ inv hinv W G Z _ _ z _ hz _
  have hF : (∃ (v : ValuativeRel F) (t : TopologicalSpace F),
      @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ) := by
    cases hinv with
    | nonarchimedean v t hF h0 => exact Or.inl ⟨v, t, hF, h0⟩
    | archimedean h => exact Or.inr h
  have : CharZero F := by
    rcases hF with ⟨_, _, _, h⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact h
    · exact RingHom.charZero (e : F →+* ℝ)
    · exact RingHom.charZero (e : F →+* ℂ)
  have : Finite (Z.affinePoints (CommAlgCat.of F K)) :=
    Langlands.AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite F Z.X K
  have : Finite (pointSubgroup K z) :=
    Finite.of_surjective _ (Z.affinePointsTarget z (CommAlgCat.of F K)).rangeRestrict_surjective
  exact finite_rigidH1_of_twisted W (pointSubgroup_le_center hz) (smul_mem_pointSubgroup z)
    (hL F K) (fun c hc hdef => hBS F K hF G Z z hz c hc fun σ τ => hdef σ τ)

/-- Kaletha 2016, Lemma 3.4, from Borel–Serre for inner forms: `InnerFormH1FiniteStatement`
implies `RigidH1FiniteStatement`. -/
theorem rigidH1FiniteReduction : RigidH1FiniteReductionStatement.{u} :=
  rigidH1Finite_of_levelProjSurjective levelProjSurjective

end Scheme

end Langlands.Endoscopy.Rigid
