import Langlands.Endoscopy.Rigid.CohomologyStatement
import Langlands.GroupScheme.Torus.PointsTensorGalois
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # The isomorphism `Ȳ_{+,tor} → H¹(u → W)` for tori (Kaletha 2016, §4.1, §4.2, §4.6) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u v

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section Levels

/-- The common refinement `(EE'/F, lcm(n, n'))` of two levels. -/
def Level.sup (i j : Level F K) : Level F K := ⟨i.subgroup ⊓ j.subgroup, PNat.lcm i.order j.order⟩

omit [IsGalois F K] in
theorem Level.le_sup_left (i j : Level F K) : i ≤ i.sup j :=
  ⟨fun _ hx => hx.1, PNat.dvd_iff.mp (PNat.dvd_lcm_left i.order j.order)⟩

omit [IsGalois F K] in
theorem Level.le_sup_right (i j : Level F K) : j ≤ i.sup j :=
  ⟨fun _ hx => hx.2, PNat.dvd_iff.mp (PNat.dvd_lcm_right i.order j.order)⟩

theorem levelProj_eq_transitionU {i j : Level F K} (h : i ≤ j) (x : U F K) :
    levelProj i x = transitionU h (levelProj j x) :=
  (x.property i j h).symm

theorem IsAlgebraicHom.mul {A : Type v} [CommGroup A] {φ ψ : U F K →* A}
    (hφ : IsAlgebraicHom φ) (hψ : IsAlgebraicHom ψ) : IsAlgebraicHom (φ * ψ) := by
  obtain ⟨i, φ', rfl⟩ := hφ
  obtain ⟨j, ψ', rfl⟩ := hψ
  refine ⟨i.sup j, φ'.comp (transitionU (Level.le_sup_left i j)) *
    ψ'.comp (transitionU (Level.le_sup_right i j)), ?_⟩
  ext x
  change φ' (levelProj i x) * ψ' (levelProj j x) =
    φ' (transitionU _ (levelProj (i.sup j) x)) * ψ' (transitionU _ (levelProj (i.sup j) x))
  rw [← levelProj_eq_transitionU, ← levelProj_eq_transitionU]

theorem IsAlgebraicHom.inv {A : Type v} [CommGroup A] {φ : U F K →* A}
    (hφ : IsAlgebraicHom φ) : IsAlgebraicHom φ⁻¹ := by
  obtain ⟨i, φ', rfl⟩ := hφ
  exact ⟨i, φ'⁻¹, rfl⟩

end Levels

section Group

variable (W : UExtension F K) {G : Type v} [CommGroup G] [MulDistribMulAction (K ≃ₐ[F] K) G]
  (Z : Subgroup G)

/-- The product of two rigid cocycles with values in a commutative group. -/
def rigidMul (z₁ z₂ : RigidCocycle W G Z) : RigidCocycle W G Z :=
  ⟨⟨fun w => z₁.val.val w * z₂.val.val w, fun v w => by
      show z₁.val.val (v * w) * z₂.val.val (v * w) =
        (z₁.val.val v * z₂.val.val v) * v • (z₁.val.val w * z₂.val.val w)
      rw [z₁.val.property, z₂.val.property, smul_mul', mul_mul_mul_comm]⟩, by
    obtain ⟨h₁, φ₁, a₁, m₁, e₁⟩ := z₁.property
    obtain ⟨h₂, φ₂, a₂, m₂, e₂⟩ := z₂.property
    exact ⟨h₁.mul h₂, φ₁ * φ₂, a₁.mul a₂, fun x => Z.mul_mem (m₁ x) (m₂ x),
      fun x => by
        change z₁.val.val _ * z₂.val.val _ = φ₁ x * φ₂ x
        rw [e₁, e₂]⟩⟩

/-- The inverse of a rigid cocycle with values in a commutative group. -/
def rigidInv (z : RigidCocycle W G Z) : RigidCocycle W G Z :=
  ⟨⟨fun w => (z.val.val w)⁻¹, fun v w => by
      show (z.val.val (v * w))⁻¹ = (z.val.val v)⁻¹ * v • (z.val.val w)⁻¹
      rw [z.val.property, smul_inv', mul_inv]⟩, by
    obtain ⟨h, φ, a, m, e⟩ := z.property
    exact ⟨h.inv, φ⁻¹, a.inv, fun x => Z.inv_mem (m x), fun x => by
      change (z.val.val _)⁻¹ = (φ x)⁻¹
      rw [e]⟩⟩

/-- The trivial rigid cocycle. -/
def rigidOne : RigidCocycle W G Z :=
  ⟨⟨fun _ => 1, fun _ _ => by rw [smul_one, mul_one]⟩,
    ⟨IsLocallyConstant.const 1, 1, ⟨Level.base, 1, rfl⟩, fun _ => Z.one_mem, fun _ => rfl⟩⟩

theorem rigidMul_congr {a a' b b' : RigidCocycle W G Z} (ha : rigidSetoid W G Z a a')
    (hb : rigidSetoid W G Z b b') : rigidSetoid W G Z (rigidMul W Z a b) (rigidMul W Z a' b') := by
  obtain ⟨g, hg⟩ := ha
  obtain ⟨h, hh⟩ := hb
  refine ⟨g * h, fun w => ?_⟩
  change a'.val.val w * b'.val.val w = (g * h)⁻¹ * (a.val.val w * b.val.val w) * w • (g * h)
  rw [hg, hh, smul_mul', mul_inv]
  ac_rfl

theorem rigidInv_congr {a a' : RigidCocycle W G Z} (ha : rigidSetoid W G Z a a') :
    rigidSetoid W G Z (rigidInv W Z a) (rigidInv W Z a') := by
  obtain ⟨g, hg⟩ := ha
  refine ⟨g⁻¹, fun w => ?_⟩
  change (a'.val.val w)⁻¹ = g⁻¹⁻¹ * (a.val.val w)⁻¹ * w • g⁻¹
  rw [hg, smul_inv', mul_inv, mul_inv, inv_inv]

/-- For commutative coefficients `H¹(u → W, Z → G)` is an abelian group under the pointwise
product of cocycles (Kaletha §4.6, Theorem 4.8). -/
instance RigidH1.instMul : Mul (RigidH1 W G Z) :=
  ⟨Quotient.map₂ (rigidMul W Z) fun _ _ ha _ _ hb => rigidMul_congr W Z ha hb⟩

instance RigidH1.instOne : One (RigidH1 W G Z) := ⟨RigidH1.mk W (rigidOne W Z)⟩

instance RigidH1.instInv : Inv (RigidH1 W G Z) :=
  ⟨Quotient.map (rigidInv W Z) fun _ _ ha => rigidInv_congr W Z ha⟩

instance RigidH1.instCommGroup : CommGroup (RigidH1 W G Z) where
  mul_assoc a b c := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => mul_assoc _ _ _)))
  one_mul a := by
    induction a using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => one_mul _)))
  mul_one a := by
    induction a using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => mul_one _)))
  inv_mul_cancel a := by
    induction a using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => inv_mul_cancel _)))
  mul_comm a b := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => mul_comm _ _)))

theorem RigidH1.mk_mul (z₁ z₂ : RigidCocycle W G Z) :
    RigidH1.mk W z₁ * RigidH1.mk W z₂ = RigidH1.mk W (rigidMul W Z z₁ z₂) := rfl

end Group

section Lattices

variable (F K)

/-- `Y = X_*(S)`: the cocharacter lattice of `S_K` with its Galois action
(`LocalDuality.torusAction`). -/
abbrev Ylat (S : CommGroupScheme (Spec (CommRingCat.of F))) :=
  cocharacterLattice (baseChanged F K S)

variable {F K}

/-- The map `X_*(S) → X_*(S')` induced by a homomorphism of commutative group schemes. -/
def latticeMap {S S' : CommGroupScheme (Spec (CommRingCat.of F))} (f : S ⟶ S') :
    Ylat F K S →ₗ[ℤ] Ylat F K S' :=
  RealTorusSpace.cocharacterMapInt ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)

/-- `I Y ⊆ Ȳ`: the span of `σ y - y` for `y ∈ Y = X_*(S)` embedded in `Ȳ = X_*(S̄)` by `q`. -/
def augmentationImage {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar) :
    Submodule ℤ (Ylat F K Sbar) :=
  Submodule.span ℤ {x | ∃ (σ : K ≃ₐ[F] K) (y : Ylat F K S),
    x = LocalDuality.torusAction F K Sbar σ (latticeMap q y) - latticeMap q y}

/-- Kaletha's `Ȳ_+ = Ȳ / I Y` (§4.1). -/
abbrev YbarPlus {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar) :=
  Ylat F K Sbar ⧸ augmentationImage (K := K) q

/-- Kaletha's `Ȳ_{+,tor}`, the torsion subgroup of `Ȳ_+` (§4.1). -/
abbrev YbarPlusTor {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar) :=
  ↥(Submodule.torsion ℤ (YbarPlus (K := K) q))

/-- The class in `Ȳ_+` of an element of `Ȳ`. -/
def YbarPlus.mk {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    (y : Ylat F K Sbar) : YbarPlus (K := K) q :=
  Submodule.Quotient.mk y

/-- The value `λ(x) ∈ S(K)` of a cocharacter `λ ∈ X_*(S_K)` at `x ∈ Kˣ`. -/
def cocharacterEval {S : CommGroupScheme (Spec (CommRingCat.of F))} (lam : Ylat F K S) (x : Kˣ) :
    affinePoints S.toGrp (CommAlgCat.of F K) :=
  (coefficientEvaluation F K S (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] lam)).toMul

open Classical in
/-- `δ_e(x) ∈ u_{E/F,n}(K)` for `x ∈ μ_n(K)`: the class of the map `Γ_{E/F} → μ_n` supported at
the identity with value `x` (Kaletha (3.3)). -/
def levelDelta (i : Level F K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) : LevelU i :=
  QuotientGroup.mk (⟨fun τ => if τ = 1 then x else 1, fun τ => by
    by_cases h : τ = 1
    · simp only [h, ite_true]
      exact hx
    · simp only [h, ite_false, one_pow]⟩ : levelR i)

/-- At the level `(E/F, n)`, the homomorphism `φ : u → S(K)` corresponds to `ȳ ∈ Ȳ` under the
composite of (4.1) `Ȳ/Y ≅ Hom(μ_n, Z)`, `ȳ ↦ (x ↦ x^{nȳ})`, and the inverse of (3.3)
`Hom(u_{E/F,n}, Z)^Γ ≅ Hom(μ_n, Z)^{N_{E/F}}`, `ψ ↦ ψ ∘ δ_e` (Kaletha §4.1, map (4.2)): the
field `E` splits `S` (its group `N` acts trivially on `Ȳ`), `ȳ` is killed by `N_{E/F}`, `nȳ` is
the image of `λ ∈ Y`, and `φ = ψ ∘ (u → u_{E/F,n})` with `ψ(δ_e(x)) = λ(x)`. -/
def CorrespondsAt {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    (i : Level F K) (ybar : Ylat F K Sbar)
    (φ : U F K →* affinePoints S.toGrp (CommAlgCat.of F K)) : Prop :=
  (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      LocalDuality.torusAction F K Sbar σ ybar = ybar) ∧
    ∑ τ : i.Quot, LocalDuality.torusAction F K Sbar (Quotient.out τ) ybar = 0 ∧
    ∃ (ψ : LevelU i →* affinePoints S.toGrp (CommAlgCat.of F K)) (lam : Ylat F K S),
      φ = ψ.comp (levelProj i) ∧ latticeMap q lam = (i.order : ℤ) • ybar ∧
      ∀ (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1), ψ (levelDelta i x hx) = cocharacterEval lam x

end Lattices

section TateNakayama

/-- A `2`-cocycle `c ∈ Z²(Γ_{E/F}, E^×)` representing the fundamental class of `E/F`, the class
with invariant `1/[E : F]`: its values are fixed by `Gal(K/E)`, and its inflation to `Γ` is a
cocycle of invariant `1/[E : F]`. -/
def IsFundamentalCocycle (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (i : Level F K) (c : i.Quot → i.Quot → Kˣ) : Prop :=
  (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ a b, Units.map (σ : K →* K) (c a b) = c a b) ∧
    IsTwoCocycle (fun σ τ : K ≃ₐ[F] K => c σ τ) ∧
    HasInvariant inv (fun σ τ => c σ τ)
      (rationalClass (1 / ((i.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ)))

/-- The Tate–Nakayama cochain `(c ∪ λ)(σ) = ∏_{a ∈ Γ_{E/F}} (σ a λ)(c(σ, a))` (Kaletha §4.3,
degenerate case of the unbalanced cup product, and the proof of Theorem 4.8); for `E`
splitting `S` the Galois action on `λ` factors through `Γ_{E/F}`. -/
def tateNakayamaCochain {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : Level F K)
    (c : i.Quot → i.Quot → Kˣ) (lam : Ylat F K S) (σ : K ≃ₐ[F] K) :
    affinePoints S.toGrp (CommAlgCat.of F K) :=
  ∏ a : i.Quot, cocharacterEval (LocalDuality.torusAction F K S (σ * Quotient.out a) lam) (c σ a)

end TateNakayama

section Family

variable (F)

/-- An object `[Z → S]` of Kaletha's category `𝒯`, together with the quotient `q : S → S̄`. -/
structure TorusObject where
  Z : GroupScheme (Spec (CommRingCat.of F))
  S : CommGroupScheme (Spec (CommRingCat.of F))
  Sbar : CommGroupScheme (Spec (CommRingCat.of F))
  z : Z ⟶ S.toGrp
  q : S ⟶ Sbar

variable {F}

/-- The data form an object of `𝒯`: `S` is a torus, `z : Z → S` is a finite subgroup, and `q`
realizes `S̄ = S/Z`, i.e. `S̄` is a torus and `q` is surjective on `K`-points with kernel
`Z(K)` (over the separably closed field `K` of characteristic `0` this characterizes the
quotient isogeny). -/
structure TorusObject.IsValid (X : TorusObject F) (K : Type u) [Field K] [Algebra F K] :
    Prop where
  isTorus : IsTorus X.S.toGrp
  isTorus_bar : IsTorus X.Sbar.toGrp
  mono : Mono X.z.hom.hom
  finite : IsFinite X.Z.X.hom
  surjective : Function.Surjective
    (affinePointsTarget X.S.toGrp (CommGroupScheme.groupHom X.q) (CommAlgCat.of F K))
  ker : ∀ g : affinePoints X.S.toGrp (CommAlgCat.of F K),
    affinePointsTarget X.S.toGrp (CommGroupScheme.groupHom X.q) (CommAlgCat.of F K) g = 1 ↔
      g ∈ pointSubgroup K X.z

/-- A family of maps `ι_{[Z → S]} : Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → S)` indexed by the objects
of `𝒯`. -/
abbrev TorusFamily (W : UExtension F K) :=
  ∀ X : TorusObject F, X.IsValid K → (YbarPlusTor (K := K) X.q ≃ SchemeRigidH1 W X.z)

/-- The properties of Kaletha's isomorphism `ι` of Theorem 4.8: it is additive; it is natural
for morphisms of `𝒯` (`f : S → S'`, `g : Z → Z'`, `f̄ : S̄ → S̄'` compatible with `z` and `q`);
for `Z(K)` trivial it is the Tate–Nakayama isomorphism `λ ↦ c ∪ λ` for every fundamental cocycle
`c` of a splitting field; and it lifts the map (4.2) `Ȳ_{+,tor} → Hom(u, Z)^Γ`, i.e. the
restriction to `u` of `ι(ȳ)` corresponds to `ȳ` at every admissible level. -/
structure IsKalethaTorusFamily (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (W : UExtension F K) (iota : TorusFamily W) : Prop where
  additive : ∀ (X : TorusObject F) (hX : X.IsValid K) (a b : YbarPlusTor (K := K) X.q),
    iota X hX (a + b) = iota X hX a * iota X hX b
  natural : ∀ (X X' : TorusObject F) (hX : X.IsValid K) (hX' : X'.IsValid K)
    (f : X.S ⟶ X'.S) (fbar : X.Sbar ⟶ X'.Sbar) (g : X.Z ⟶ X'.Z)
    (hz : X.z ≫ CommGroupScheme.groupHom f = g ≫ X'.z) (_ : X.q ≫ fbar = f ≫ X'.q)
    (y : YbarPlusTor (K := K) X.q) (y' : YbarPlusTor (K := K) X'.q) (ybar : Ylat F K X.Sbar),
    YbarPlus.mk X.q ybar = y.val → YbarPlus.mk X'.q (latticeMap fbar ybar) = y'.val →
    iota X' hX' y' = schemeMap W X.z X'.z (CommGroupScheme.groupHom f) g hz (iota X hX y)
  tateNakayama : ∀ (X : TorusObject F) (hX : X.IsValid K), pointSubgroup K X.z = ⊥ →
    ∀ (y : YbarPlusTor (K := K) X.q) (lam : Ylat F K X.S),
      YbarPlus.mk X.q (latticeMap X.q lam) = y.val →
    ∀ (i : Level F K) (c : i.Quot → i.Quot → Kˣ), IsFundamentalCocycle inv i c →
      (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
        ∀ m : Ylat F K X.S, LocalDuality.torusAction F K X.S σ m = m) →
      ∃ x : LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints X.S.toGrp (CommAlgCat.of F K)),
        (∃ zc : Cocycle (K ≃ₐ[F] K) (affinePoints X.S.toGrp (CommAlgCat.of F K)),
          zc.val = tateNakayamaCochain i c lam ∧ Quotient.mk _ zc = x.val) ∧
        iota X hX y = schemeInflation W X.z x
  lifts : ∀ (X : TorusObject F) (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q)
    (ybar : Ylat F K X.Sbar) (i : Level F K), YbarPlus.mk X.q ybar = y.val →
    (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      LocalDuality.torusAction F K X.Sbar σ ybar = ybar) →
    ∑ τ : i.Quot, LocalDuality.torusAction F K X.Sbar (Quotient.out τ) ybar = 0 →
    (i.order : ℤ) • ybar ∈ LinearMap.range (latticeMap (K := K) X.q) →
    ∀ zc : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z),
      RigidH1.mk W zc = iota X hX y → CorrespondsAt X.q i ybar (restrictCocycle W zc)

end Family

end Langlands.Endoscopy.Rigid
