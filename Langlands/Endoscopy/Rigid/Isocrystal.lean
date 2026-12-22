import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Basic isocrystals and rigid inner twists (Kaletha, *Rigid inner forms vs isocrystals*, §3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u v

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section ProTorus

variable (F K)

/-- Kottwitz's pro-torus `𝔻 = lim_E 𝔾_m` (transition maps `[E' : E]`-th powers) on `K`-points:
families `(x_N)` indexed by the open normal subgroups `N = Gal(K/E)` with
`x_{N'}^{[N : N']} = x_N` for `N' ≤ N`. -/
def dSubgroup : Subgroup (OpenNormalSubgroup (K ≃ₐ[F] K) → Kˣ) where
  carrier := {x | ∀ N N' : OpenNormalSubgroup (K ≃ₐ[F] K),
    (N' : Subgroup (K ≃ₐ[F] K)) ≤ N → x N' ^ (N' : Subgroup (K ≃ₐ[F] K)).relIndex N = x N}
  one_mem' N N' _ := by simp
  mul_mem' {x y} hx hy N N' h := by
    change (x N' * y N') ^ _ = x N * y N
    rw [mul_pow, hx N N' h, hy N N' h]
  inv_mem' {x} hx N N' h := by
    change (x N')⁻¹ ^ _ = (x N)⁻¹
    rw [inv_pow, hx N N' h]

/-- `𝔻(K)`. -/
abbrev DPoints := ↥(dSubgroup F K)

variable {F K}

/-- The Galois action on `𝔻(K)`, componentwise on the levels. -/
def dAction (σ : K ≃ₐ[F] K) : DPoints F K →* DPoints F K where
  toFun x := ⟨fun N => Units.map (σ : K →* K) (x.val N), fun N N' h => by
    rw [← map_pow, x.property N N' h]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ _ _)

instance : TopologicalSpace (OpenNormalSubgroup (K ≃ₐ[F] K) → Kˣ) :=
  @Pi.topologicalSpace _ _ fun _ => ⊥

variable (F K)

/-- An extension `1 → 𝔻 → 𝓔 → Γ → 1` of topological groups ("vs isocrystals", (3.1)). The
kernel `𝔻(K)` carries its own topology: `incl` is a topological embedding. -/
structure DExtension where
  carrier : Type u
  [group : Group carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalGroup : IsTopologicalGroup carrier]
  incl : DPoints F K →* carrier
  continuous_incl : Continuous incl
  injective_incl : Function.Injective incl
  isEmbedding_incl : Topology.IsEmbedding incl
  proj : carrier →* (K ≃ₐ[F] K)
  continuous_proj : Continuous proj
  surjective_proj : Function.Surjective proj
  range_incl : incl.range = proj.ker
  conj_incl : ∀ (w : carrier) (x : DPoints F K), w * incl x * w⁻¹ = incl (dAction (proj w) x)

attribute [instance] DExtension.group DExtension.topologicalSpace DExtension.isTopologicalGroup

variable {F K}

/-- The class of `𝓔` is Kottwitz's distinguished element of `H²(Γ, 𝔻)`, the image of
`1 ∈ ℤ̂ = lim H²(Γ, μ_{[E:F]})` under `𝕞 → 𝔻`: for a continuous section `s` and
`ξ(σ, τ) = s(σ) s(τ) s(στ)⁻¹`, the projection of `ξ` to each level `E` has invariant `1/[E : F]`. -/
def DExtension.IsDistinguished (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (E : DExtension F K) : Prop :=
  ∃ (s : (K ≃ₐ[F] K) → E.carrier) (ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → DPoints F K),
    Continuous s ∧ (∀ σ, E.proj (s σ) = σ) ∧
    (∀ σ τ, E.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) ∧
    ∀ N : OpenNormalSubgroup (K ≃ₐ[F] K),
      HasInvariant inv (fun σ τ => (ξ σ τ).val N)
        (rationalClass (1 / ((N : Subgroup (K ≃ₐ[F] K)).index : ℚ)))

end ProTorus

section Phi

theorem index_ne_zero_of_openNormal (N : OpenNormalSubgroup (K ≃ₐ[F] K)) :
    (N : Subgroup (K ≃ₐ[F] K)).index ≠ 0 := by
  have : Finite ((K ≃ₐ[F] K) ⧸ (N : Subgroup (K ≃ₐ[F] K))) :=
    Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen
  exact Subgroup.index_ne_zero_of_finite

/-- The level `(E/F, [E : F])` attached to `N = Gal(K/E)`. -/
def Level.ofSubgroup (N : OpenNormalSubgroup (K ≃ₐ[F] K)) : Level F K :=
  ⟨N, ⟨(N : Subgroup (K ≃ₐ[F] K)).index, Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N)⟩⟩

theorem Level.ofSubgroup_dvd (N : OpenNormalSubgroup (K ≃ₐ[F] K)) :
    ((Level.ofSubgroup N).order : ℕ) ∣ 1 * ((Level.ofSubgroup N).subgroup :
      Subgroup (K ≃ₐ[F] K)).index := by
  rw [one_mul]
  rfl

theorem levelCharacter_transitionU {i j : Level F K} (h : i ≤ j)
    (hi : (i.order : ℕ) ∣ 1 * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (hj : (j.order : ℕ) ∣ 1 * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index) (y : LevelU j) :
    levelCharacter i 1 hi (transitionU h y) =
      levelCharacter j 1 hj y ^ ((j.order : ℕ) / (i.order : ℕ)) := by
  induction y using QuotientGroup.induction_on with
  | H f =>
    change ∏ a : i.Quot, (∏ b ∈ fibre h a, f.val b ^ ((j.order : ℕ) / (i.order : ℕ))) ^ 1 =
      (∏ b : j.Quot, f.val b ^ 1) ^ ((j.order : ℕ) / (i.order : ℕ))
    simp only [pow_one]
    have key : ∀ g : j.Quot → Kˣ, ∏ a : i.Quot, ∏ b ∈ fibre h a,
        g b ^ ((j.order : ℕ) / (i.order : ℕ)) = (∏ b, g b) ^ ((j.order : ℕ) / (i.order : ℕ)) := by
      intro g
      rw [← Finset.prod_pow]
      classical
      unfold fibre
      convert Finset.prod_fiberwise (Finset.univ : Finset j.Quot) (quotMap h)
        (fun b => g b ^ ((j.order : ℕ) / (i.order : ℕ)))
    exact key f.val

theorem Level.ofSubgroup_le {N N' : OpenNormalSubgroup (K ≃ₐ[F] K)}
    (h : (N' : Subgroup (K ≃ₐ[F] K)) ≤ N) : Level.ofSubgroup N ≤ Level.ofSubgroup N' :=
  ⟨h, Subgroup.index_dvd_of_le h⟩

/-- Kaletha's homomorphism `φ : u → 𝔻` ("vs isocrystals", Lemma 3.1): at the level `E`,
`φ(x)_E = (∏_{τ ∈ Γ_{E/F}} f(τ))⁻¹` for `f ∈ Res_{E/F} μ_{[E:F]}` representing the image of `x` in
`u_{E/F, [E:F]}`, i.e. `-N_{E/F}` followed by `μ_{[E:F]} ⊆ 𝔾_m`. -/
def phiToD : U F K →* DPoints F K where
  toFun x := ⟨fun N => (levelCharacter (Level.ofSubgroup N) 1 (Level.ofSubgroup_dvd N)
      (levelProj (Level.ofSubgroup N) x))⁻¹, fun N N' h => by
    change ((levelCharacter (Level.ofSubgroup N') 1 (Level.ofSubgroup_dvd N')
        (levelProj (Level.ofSubgroup N') x))⁻¹) ^ _ =
      (levelCharacter (Level.ofSubgroup N) 1 (Level.ofSubgroup_dvd N)
        (levelProj (Level.ofSubgroup N) x))⁻¹
    rw [inv_pow, levelProj_eq_transitionU (Level.ofSubgroup_le h) x,
      levelCharacter_transitionU (Level.ofSubgroup_le h) _ (Level.ofSubgroup_dvd N')]
    congr 2
    change (N' : Subgroup (K ≃ₐ[F] K)).relIndex N =
      (N' : Subgroup (K ≃ₐ[F] K)).index / (N : Subgroup (K ≃ₐ[F] K)).index
    rw [← Subgroup.relIndex_mul_index h,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N))]⟩
  map_one' := Subtype.ext (funext fun N => by simp)
  map_mul' x y := Subtype.ext (funext fun N => by
    change (levelCharacter _ 1 _ (levelProj _ (x * y)))⁻¹ =
      (levelCharacter _ 1 _ (levelProj _ x))⁻¹ * (levelCharacter _ 1 _ (levelProj _ y))⁻¹
    rw [map_mul, map_mul, mul_inv])

/-- A homomorphism of extensions realizing `𝓔` as the push-out of `W` along `φ`
("vs isocrystals", diagram (3.13)). -/
structure IsPushoutMap (W : UExtension F K) (E : DExtension F K) (f : W.carrier →* E.carrier) :
    Prop where
  continuous : Continuous f
  incl : ∀ x, f (W.incl x) = E.incl (phiToD x)
  proj : ∀ w, E.proj (f w) = W.proj w

end Phi

section Basic

variable (E : DExtension F K)

/-- `𝓔` acts on `K`-points through `𝓔 → Γ`. -/
instance DExtension.pointAction (G : Type v) [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] :
    MulDistribMulAction E.carrier G :=
  MulDistribMulAction.compHom G E.proj

/-- The homomorphism `x ↦ λ(x)` from `Kˣ` to `S(K)` for a cocharacter `λ` of `S_K`. -/
def cocharacterEvalHom {S : CommGroupScheme (Spec (CommRingCat.of F))} (lam : Ylat F K S) :
    Kˣ →* affinePoints S.toGrp (CommAlgCat.of F K) where
  toFun x := cocharacterEval lam x
  map_one' := by
    change (coefficientEvaluation F K S (Additive.ofMul 1 ⊗ₜ[ULift.{u} ℤ] lam)).toMul = 1
    rw [ofMul_one, TensorProduct.zero_tmul, map_zero]
    rfl
  map_mul' x y := by
    change (coefficientEvaluation F K S (Additive.ofMul (x * y) ⊗ₜ[ULift.{u} ℤ] lam)).toMul =
      (coefficientEvaluation F K S (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] lam)).toMul *
        (coefficientEvaluation F K S (Additive.ofMul y ⊗ₜ[ULift.{u} ℤ] lam)).toMul
    rw [ofMul_mul, TensorProduct.add_tmul, map_add]
    rfl

variable {G : GroupScheme (Spec (CommRingCat.of F))} {C : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A basic cocycle: a locally constant cocycle of `𝓔` in `G(K)` whose restriction to `𝔻` is an
algebraic homomorphism `𝔻 → Z(G)`, given at some level `E` by `x ↦ c(λ(x_E))` for a cocharacter `λ`
of the centre `c : C → G` ("vs isocrystals" §3.1; algebraic homomorphisms `𝔻 → Z(G)` factor through
some `𝔾_m` level and the connected centre). -/
def IsBasicCocycle (c : C.toGrp ⟶ G) (z : Cocycle E.carrier (G.affinePoints (CommAlgCat.of F K))) :
    Prop :=
  IsLocallyConstant z.val ∧ ∃ (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (lam : Ylat F K C),
    ∀ x : DPoints F K, z.val (E.incl x) =
      affinePointsTarget C.toGrp c (CommAlgCat.of F K) (cocharacterEvalHom lam (x.val N))

/-- Kottwitz's `B(G)_bas` in Kaletha's presentation ("vs isocrystals" §3.1): basic cocycles of `𝓔`
modulo `G(K)`-coboundaries; `c : C → G` is the centre of `G`. -/
def BasicH1 (c : C.toGrp ⟶ G) : Type u :=
  Quotient (Setoid.comap (Subtype.val : {z // IsBasicCocycle E c z} → _)
    (cohomologySetoid E.carrier (G.affinePoints (CommAlgCat.of F K))))

end Basic

section Comparison

variable {W : UExtension F K} {E : DExtension F K} {f : W.carrier →* E.carrier}
  (hf : IsPushoutMap W E f) {G : GroupScheme (Spec (CommRingCat.of F))}
  {C : CommGroupScheme (Spec (CommRingCat.of F))} (c : C.toGrp ⟶ G)

include hf in
/-- The rigid cocycle `w ↦ z(f(w))` obtained from a basic cocycle `z` of `𝓔` through the push-out
map `f : W → 𝓔`; its restriction to `u` is `x ↦ c(λ(φ(x)_E))`, which factors through `u_{E/F,[E:F]}`. -/
def comparisonCocycle (z : {z // IsBasicCocycle E c z}) :
    RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K c) := by
  refine ⟨⟨fun w => z.val.val (f w), fun v w => ?_⟩, ?_⟩
  · change z.val.val (f (v * w)) = z.val.val (f v) * W.proj v • z.val.val (f w)
    rw [map_mul, z.val.property]
    change z.val.val (f v) * E.proj (f v) • z.val.val (f w) = _
    rw [hf.proj]
  · obtain ⟨hlc, N, lam, hz⟩ := z.property
    refine ⟨hlc.comp_continuous hf.continuous,
      ((affinePointsTarget C.toGrp c (CommAlgCat.of F K)).comp ((cocharacterEvalHom lam).comp
        (invMonoidHom.comp (levelCharacter (Level.ofSubgroup N) 1 (Level.ofSubgroup_dvd N))))).comp
        (levelProj (Level.ofSubgroup N)), ⟨Level.ofSubgroup N, _, rfl⟩, fun x => ⟨_, rfl⟩,
      fun x => ?_⟩
    change z.val.val (f (W.incl x)) = _
    rw [hf.incl, hz]
    rfl

include hf in
/-- Kaletha's comparison map `B(G)_bas → H¹(u → W, Z(G) → G)` ("vs isocrystals", (3.14)):
composition of cocycles with the push-out map `W → 𝓔`; `c : C → G` is the centre of `G`. -/
def comparisonMap : BasicH1 E c → SchemeRigidH1 W c :=
  Quotient.lift (fun z => RigidH1.mk W (comparisonCocycle hf c z)) fun z₁ z₂ h => by
    obtain ⟨a, ha⟩ := h
    refine Quotient.sound ⟨a, fun w => ?_⟩
    change z₂.val.val (f w) = a⁻¹ * z₁.val.val (f w) * W.proj w • a
    rw [ha]
    change a⁻¹ * z₁.val.val (f w) * E.proj (f w) • a = _
    rw [hf.proj]

end Comparison

end Langlands.Endoscopy.Rigid
