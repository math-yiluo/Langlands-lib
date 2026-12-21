import Langlands.Endoscopy.Rigid.Cohomology
import Langlands.GroupScheme.LocalGroupIso

/-! # Rigid inner twists (Kaletha 2016, §5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

variable (F K) in
/-- The test object `Spec K → Spec F` of `K`-points. A natural family of isomorphisms on the
points over it (`GroupScheme.LocalGroupIso`) is an isomorphism of the base changes to `K`. -/
abbrev pointTest : Over (Spec (CommRingCat.of F)) :=
  (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))

/-- The isomorphism `G(K) ≃ G'(K)` induced by an isomorphism `ψ : G_K ≅ G'_K`. -/
def isoPoints {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (ψ : LocalGroupIso G G' (pointTest F K)) :
    G.affinePoints (CommAlgCat.of F K) ≃* G'.affinePoints (CommAlgCat.of F K) :=
  ψ.toFun (𝟙 (pointTest F K))

/-- The trivial rigid cocycle `1 ∈ Z¹(u → W, Z → G)`. -/
def trivialRigidCocycle (W : UExtension F K) (G : Type*) [Group G]
    [MulDistribMulAction (K ≃ₐ[F] K) G] (Z : Subgroup G) : RigidCocycle W G Z :=
  ⟨⟨fun _ => 1, fun _ _ => by rw [smul_one, mul_one]⟩,
    ⟨IsLocallyConstant.const 1, 1, ⟨Level.base, 1, rfl⟩, fun _ => Z.one_mem, fun _ => rfl⟩⟩

variable (W : UExtension F K)

/-- A rigid inner twist `(ψ, z) : G → G'` realized by `Z` (Kaletha §5.1): a group scheme `G'`
over `F`, an isomorphism `ψ : G → G'` over `K`, and `z ∈ Z¹(u → W, Z → G)` with
`ψ⁻¹ ∘ σ(ψ) = Ad(z̄(σ))` for `σ ∈ Γ`, where `σ(ψ) = σ ∘ ψ ∘ σ⁻¹` and `z̄(σ)` is the image of
`z(w)` for any `w ↦ σ`. The condition is imposed on `K`-points, which are Zariski dense in
`G_K` when `G` is smooth and `K` separably closed. -/
structure RigidInnerTwist (G : GroupScheme (Spec (CommRingCat.of F)))
    {Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G) where
  target : GroupScheme (Spec (CommRingCat.of F))
  iso : LocalGroupIso G target (pointTest F K)
  cocycle : RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z)
  twist : ∀ (w : W.carrier) (g : G.affinePoints (CommAlgCat.of F K)),
    (isoPoints iso).symm (W.proj w • (isoPoints iso) ((W.proj w)⁻¹ • g)) =
      cocycle.val.val w * g * (cocycle.val.val w)⁻¹

namespace RigidInnerTwist

variable {W} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

/-- An isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner twists (Kaletha §5.1): an
isomorphism `f : G₁ → G₂` over `F` and `g ∈ G(K)` with `z₂(w) = g z₁(w) w(g)⁻¹` and
`ψ₂ ∘ Ad(g) = f ∘ ψ₁`. -/
structure Iso (t₁ t₂ : RigidInnerTwist W G z) where
  hom : t₁.target ≅ t₂.target
  element : G.affinePoints (CommAlgCat.of F K)
  cocycle_eq : ∀ w : W.carrier, t₂.cocycle.val.val w =
    element * t₁.cocycle.val.val w * W.proj w • element⁻¹
  comm : ∀ x : G.affinePoints (CommAlgCat.of F K),
    (isoPoints t₂.iso) (element * x * element⁻¹) =
      t₁.target.affinePointsTarget hom.hom (CommAlgCat.of F K) ((isoPoints t₁.iso) x)

/-- Two rigid inner twists are isomorphic. -/
def IsIsomorphic (t₁ t₂ : RigidInnerTwist W G z) : Prop := Nonempty (Iso t₁ t₂)

/-- The class `[z] ∈ H¹(u → W, Z → G)` of a rigid inner twist. -/
def cohomologyClass (t : RigidInnerTwist W G z) : SchemeRigidH1 W z :=
  RigidH1.mk W t.cocycle

end RigidInnerTwist

/-- The trivial rigid inner twist `(id, 1) : G → G`. -/
def RigidInnerTwist.trivial (G : GroupScheme (Spec (CommRingCat.of F)))
    {Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G) : RigidInnerTwist W G z where
  target := G
  iso := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  cocycle := trivialRigidCocycle W _ _
  twist w g := by
    change (W.proj w • ((W.proj w)⁻¹ • g)) = 1 * g * 1⁻¹
    rw [smul_inv_smul, one_mul, inv_one, mul_one]

section Invariant

variable {W} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

/-- The centralizer in `G(K)` of a `K`-point. -/
abbrev pointCentralizer (δ : G.affinePoints (CommAlgCat.of F K)) :
    Subgroup (G.affinePoints (CommAlgCat.of F K)) :=
  Subgroup.centralizer {δ}

/-- The cocycle `w ↦ g⁻¹ z(w) w(g)` of Kaletha §5.1 takes values in the centralizer of `δ` when
`δ` is rational and `ψ(g δ g⁻¹)` is rational. -/
theorem invariantValue_mem (t : RigidInnerTwist W G z) (δ : G.affinePoints (CommAlgCat.of F K))
    (hδ : ∀ σ : K ≃ₐ[F] K, σ • δ = δ) (g : G.affinePoints (CommAlgCat.of F K))
    (hg : ∀ σ : K ≃ₐ[F] K, σ • (isoPoints t.iso) (g * δ * g⁻¹) = (isoPoints t.iso) (g * δ * g⁻¹))
    (w : W.carrier) :
    g⁻¹ * t.cocycle.val.val w * W.proj w • g ∈ pointCentralizer δ := by
  have key : t.cocycle.val.val w * (W.proj w • g) * δ * (W.proj w • g)⁻¹ *
      (t.cocycle.val.val w)⁻¹ = g * δ * g⁻¹ := by
    have h := t.twist w (W.proj w • (g * δ * g⁻¹))
    rw [inv_smul_smul, hg, MulEquiv.symm_apply_apply, smul_mul', smul_mul', hδ, smul_inv'] at h
    rw [h]
    group
  rw [pointCentralizer, Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have : g⁻¹ * t.cocycle.val.val w * W.proj w • g * h *
      (g⁻¹ * t.cocycle.val.val w * W.proj w • g)⁻¹ = h := by
    calc _ = g⁻¹ * (t.cocycle.val.val w * (W.proj w • g) * h * (W.proj w • g)⁻¹ *
          (t.cocycle.val.val w)⁻¹) * g := by group
      _ = h := by rw [key]; group
  calc h * (g⁻¹ * t.cocycle.val.val w * W.proj w • g) =
      (g⁻¹ * t.cocycle.val.val w * W.proj w • g * h *
        (g⁻¹ * t.cocycle.val.val w * W.proj w • g)⁻¹) *
          (g⁻¹ * t.cocycle.val.val w * W.proj w • g) := by rw [this]
    _ = _ := by group

variable (K G) in
/-- Rational `K`-points of `G`, i.e. `G(F)` inside `G(K)`. -/
abbrev RationalPoint := {δ : G.affinePoints (CommAlgCat.of F K) // ∀ σ : K ≃ₐ[F] K, σ • δ = δ}

/-- The Galois action on the centralizer of a rational point. -/
instance (δ : RationalPoint K G) : MulDistribMulAction (K ≃ₐ[F] K) ↥(pointCentralizer δ.val) where
  smul σ c := ⟨σ • c.val, by
    show σ • c.val ∈ Subgroup.centralizer {δ.val}
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    have hc := Subgroup.mem_centralizer_iff.mp c.property δ.val rfl
    calc δ.val * σ • c.val = σ • δ.val * σ • c.val := by rw [δ.property σ]
      _ = σ • (δ.val * c.val) := (smul_mul' σ _ _).symm
      _ = σ • (c.val * δ.val) := by rw [hc]
      _ = σ • c.val * σ • δ.val := smul_mul' σ _ _
      _ = σ • c.val * δ.val := by rw [δ.property σ]⟩
  one_smul c := Subtype.ext (one_smul _ c.val)
  mul_smul σ τ c := Subtype.ext (mul_smul σ τ c.val)
  smul_mul σ c d := Subtype.ext (smul_mul' σ c.val d.val)
  smul_one σ := Subtype.ext (smul_one σ)

/-- An element `δ̇' = (G', ψ, z, δ')` of Kaletha's category `𝒞_Z(δ)` (§5.1) with a chosen
`g ∈ G(K)` such that `ψ(g δ g⁻¹) = δ'`: `δ'` is a rational point of `G'` stably conjugate to `δ`.
The field `smooth` records that `g` is fixed by an open subgroup of `Γ`, which holds for every
`K`-point of an algebraic group. -/
structure StableConjugate (t : RigidInnerTwist W G z) (δ : RationalPoint K G) where
  point : t.target.affinePoints (CommAlgCat.of F K)
  rational : ∀ σ : K ≃ₐ[F] K, σ • point = point
  conj : G.affinePoints (CommAlgCat.of F K)
  conj_eq : isoPoints t.iso (conj * δ.val * conj⁻¹) = point
  smooth : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • conj

/-- The cocycle `w ↦ g⁻¹ z(w) w(g)` with values in the centralizer `S(K)` of `δ`, an element of
`Z¹(u → W, Z → S)` (Kaletha §5.1). The hypothesis `hsurj` is the surjectivity of
`u → u_{E/F,n}` (Kaletha §3.1), used to see the restriction to `u` as an algebraic homomorphism
into `S`. -/
def invariantCocycle (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t : RigidInnerTwist W G z} {δ : RationalPoint K G} (d : StableConjugate t δ) :
    RigidCocycle W ↥(pointCentralizer δ.val)
      ((pointSubgroup K z).subgroupOf (pointCentralizer δ.val)) := by
  have hcen := pointSubgroup_le_center (K := K) hz
  have hval : ∀ w, d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj ∈ pointCentralizer δ.val :=
    fun w => invariantValue_mem t δ.val δ.property d.conj
      (fun σ => by rw [d.conj_eq, d.rational]) w
  have hZC : ∀ x, x ∈ pointSubgroup K z → x ∈ pointCentralizer δ.val := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun h hh => by
      rw [Set.mem_singleton_iff] at hh
      subst hh
      exact (Subgroup.mem_center_iff.mp (hcen hx)) _
  refine ⟨⟨fun w => ⟨_, hval w⟩, fun v w => Subtype.ext ?_⟩, ?_⟩
  · change d.conj⁻¹ * t.cocycle.val.val (v * w) * W.proj (v * w) • d.conj =
      d.conj⁻¹ * t.cocycle.val.val v * W.proj v • d.conj *
        W.proj v • (d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj)
    rw [t.cocycle.val.property, W.smul_def, map_mul, mul_smul, smul_mul', smul_mul', smul_inv']
    group
  · obtain ⟨hlc, φ, ⟨i, ψ, hψ⟩, hZφ, hφ⟩ := t.cocycle.property
    have hψC : ∀ y, ψ y ∈ pointCentralizer δ.val := fun y => by
      obtain ⟨x, rfl⟩ := hsurj i y
      have := hZφ x
      rw [hψ] at this
      exact hZC _ this
    refine ⟨?_, (ψ.codRestrict _ hψC).comp (levelProj i), ⟨i, ψ.codRestrict _ hψC, rfl⟩,
      fun x => ?_, fun x => Subtype.ext ?_⟩
    · refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
      exact ((IsLocallyConstant.const _).mul hlc).mul (d.smooth.comp_continuous W.continuous_proj)
    · change ψ (levelProj i x) ∈ pointSubgroup K z
      rw [← MonoidHom.comp_apply, ← hψ]
      exact hZφ x
    · change d.conj⁻¹ * t.cocycle.val.val (W.incl x) * W.proj (W.incl x) • d.conj =
        ψ (levelProj i x)
      have hc : ψ (levelProj i x) ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F K)) :=
        hcen (by have := hZφ x; rwa [hψ] at this)
      rw [W.proj_incl, one_smul, hφ, hψ, MonoidHom.comp_apply, mul_assoc,
        ← (Subgroup.mem_center_iff.mp hc) d.conj, inv_mul_cancel_left]

/-- Kaletha's invariant `inv(δ, δ̇') ∈ H¹(u → W, Z → S)`, `S` the centralizer of `δ` (§5.1). -/
def invariant (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t : RigidInnerTwist W G z} {δ : RationalPoint K G} (d : StableConjugate t δ) :
    RigidH1 W ↥(pointCentralizer δ.val)
      ((pointSubgroup K z).subgroupOf (pointCentralizer δ.val)) :=
  RigidH1.mk W (invariantCocycle hz hsurj d)

end Invariant

end Langlands.Endoscopy.Rigid
