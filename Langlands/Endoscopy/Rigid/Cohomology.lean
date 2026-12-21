import Langlands.Endoscopy.Rigid.Gerbe
import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.Rational.Characters

/-! # The cohomology set `H¹(u → W, Z → G)` (Kaletha 2016, §3.2–§3.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- A left cocycle takes the value `1` at `1`. -/
theorem cocycle_one {Γ : Type*} {G : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    (z : Cocycle Γ G) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [one_mul, one_smul] at h
  exact (mul_left_cancel (a := z.val 1) (by rw [mul_one]; exact h)).symm

/-- The coarsest level `(F/F, 1)`. -/
def Level.base : Level F K :=
  ⟨{ toOpenSubgroup := ⊤, isNormal' := by
      change (⊤ : Subgroup (K ≃ₐ[F] K)).Normal
      infer_instance }, 1⟩

section Generic

variable (W : UExtension F K)

theorem UExtension.proj_incl (x : U F K) : W.proj (W.incl x) = 1 := by
  have : W.incl x ∈ W.incl.range := ⟨x, rfl⟩
  rw [W.range_incl] at this
  exact this

/-- `W` acts on `K`-points through `W → Γ`: the Galois action inflated to `W`. -/
instance UExtension.pointAction (G : Type v) [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] :
    MulDistribMulAction W.carrier G :=
  MulDistribMulAction.compHom G W.proj

theorem UExtension.smul_def {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G]
    (w : W.carrier) (g : G) : w • g = W.proj w • g := rfl

variable (G : Type v) [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] (Z : Subgroup G)

/-- A cocycle `z : W → G` belongs to `Z¹(u → W, Z → G)`: it is continuous for the discrete
topology on `G`, and its restriction to `u` is an algebraic homomorphism `u → Z`
(Kaletha §3.2). -/
def IsRigidCocycle (z : Cocycle W.carrier G) : Prop :=
  IsLocallyConstant z.val ∧
    ∃ φ : U F K →* G, IsAlgebraicHom φ ∧ (∀ x, φ x ∈ Z) ∧ ∀ x, z.val (W.incl x) = φ x

/-- Kaletha's `Z¹(u → W, Z → G)`. -/
abbrev RigidCocycle := {z : Cocycle W.carrier G // IsRigidCocycle W G Z z}

/-- Cohomology by the action of `G`: `z₂(w) = g z₁(w) w(g)⁻¹` (Kaletha §3.2, §5.1); in the
convention of `TwistedConjugacy.cohomologySetoid`, `z₂(w) = a⁻¹ z₁(w) w(a)` with `a = g⁻¹`. -/
def rigidSetoid : Setoid (RigidCocycle W G Z) :=
  Setoid.comap Subtype.val (cohomologySetoid W.carrier G)

/-- Kaletha's `H¹(u → W, Z → G) = Z¹(u → W, Z → G)/B¹(W, G)`. -/
abbrev RigidH1 := Quotient (rigidSetoid W G Z)

variable {G Z}

/-- The class of a rigid cocycle. -/
def RigidH1.mk (z : RigidCocycle W G Z) : RigidH1 W G Z := Quotient.mk _ z

/-- Inflation of a Galois cocycle along `W → Γ`. -/
def inflateCocycle (c : Cocycle (K ≃ₐ[F] K) G) : Cocycle W.carrier G :=
  ⟨fun w => c.val (W.proj w), fun v w => by
    change c.val (W.proj (v * w)) = c.val (W.proj v) * W.proj v • c.val (W.proj w)
    rw [map_mul, c.property]⟩

theorem isRigidCocycle_inflateCocycle (c : Cocycle (K ≃ₐ[F] K) G)
    (hc : IsLocallyConstant c.val) : IsRigidCocycle W G Z (inflateCocycle W c) := by
  refine ⟨hc.comp_continuous W.continuous_proj, 1, ?_, fun _ => Z.one_mem, fun x => ?_⟩
  · exact ⟨Level.base, 1, rfl⟩
  · change c.val (W.proj (W.incl x)) = 1
    rw [W.proj_incl]
    exact cocycle_one c

/-- The inflation `H¹(Γ, G) → H¹(u → W, Z → G)` on classes with a locally constant
representative (Kaletha (3.4)); the representative is chosen and the class does not depend on
the choice. -/
def inflation (x : LocallyConstantH1 (K ≃ₐ[F] K) G) : RigidH1 W G Z :=
  RigidH1.mk W ⟨inflateCocycle W (Classical.choose x.property),
    isRigidCocycle_inflateCocycle W _ (Classical.choose_spec x.property).1⟩

/-- Kaletha's `Hom(u, Z)^Γ`: algebraic Galois-equivariant homomorphisms `u → G` with values
in `Z`. -/
def InvariantHom (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G] (Z : Subgroup G) : Type _ :=
  {φ : U F K →* G // IsAlgebraicHom φ ∧ (∀ x, φ x ∈ Z) ∧
    ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x}

/-- The restriction of a rigid cocycle to `u`, a homomorphism `u → Z`. -/
def restrictCocycle (z : RigidCocycle W G Z) : U F K →* G where
  toFun x := z.val.val (W.incl x)
  map_one' := by
    change z.val.val (W.incl 1) = 1
    rw [map_one]
    exact cocycle_one z.val
  map_mul' x y := by
    change z.val.val (W.incl (x * y)) = z.val.val (W.incl x) * z.val.val (W.incl y)
    rw [map_mul, z.val.property, W.smul_def, W.proj_incl, one_smul]

theorem restrictCocycle_apply (z : RigidCocycle W G Z) (x : U F K) :
    restrictCocycle W z x = z.val.val (W.incl x) := rfl

theorem restrictCocycle_eq (z : RigidCocycle W G Z) :
    ∃ φ : U F K →* G, IsAlgebraicHom φ ∧ (∀ x, φ x ∈ Z) ∧ restrictCocycle W z = φ := by
  obtain ⟨_, φ, hφ, hZφ, hz⟩ := z.property
  exact ⟨φ, hφ, hZφ, MonoidHom.ext hz⟩

theorem isAlgebraicHom_restrictCocycle (z : RigidCocycle W G Z) :
    IsAlgebraicHom (restrictCocycle W z) := by
  obtain ⟨φ, hφ, _, h⟩ := restrictCocycle_eq W z
  rw [h]
  exact hφ

theorem restrictCocycle_mem (z : RigidCocycle W G Z) (x : U F K) :
    restrictCocycle W z x ∈ Z := by
  obtain ⟨φ, _, hZφ, h⟩ := restrictCocycle_eq W z
  rw [h]
  exact hZφ x

theorem cocycle_smul_inv (z : Cocycle W.carrier G) (w : W.carrier) :
    w • z.val w⁻¹ = (z.val w)⁻¹ := by
  have h := z.property w w⁻¹
  rw [mul_inv_cancel, cocycle_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

variable (hZ : Z ≤ Subgroup.center G) (hZσ : ∀ (σ : K ≃ₐ[F] K) (g : G), g ∈ Z → σ • g ∈ Z)

include hZ hZσ in
/-- The restriction of a rigid cocycle to `u` is Galois equivariant (Kaletha (3.4)). -/
theorem restrictCocycle_smul (z : RigidCocycle W G Z) (σ : K ≃ₐ[F] K) (x : U F K) :
    restrictCocycle W z (σ • x) = σ • restrictCocycle W z x := by
  obtain ⟨w, rfl⟩ := W.surjective_proj σ
  have hmem : W.proj w • restrictCocycle W z x ∈ Z := hZσ _ _ (restrictCocycle_mem W z x)
  rw [restrictCocycle_apply, ← W.conj_incl, z.val.property, z.val.property, mul_smul,
    W.smul_def (W.incl x), W.proj_incl, one_smul, cocycle_smul_inv]
  change z.val.val w * W.proj w • restrictCocycle W z x * (z.val.val w)⁻¹ =
    W.proj w • restrictCocycle W z x
  rw [(Subgroup.mem_center_iff.mp (hZ hmem)) (z.val.val w), mul_inv_cancel_right]

include hZ in
theorem restrictCocycle_congr {z₁ z₂ : RigidCocycle W G Z} (h : rigidSetoid W G Z z₁ z₂) :
    restrictCocycle W z₁ = restrictCocycle W z₂ := by
  obtain ⟨a, ha⟩ := h
  ext x
  have hc := (Subgroup.mem_center_iff.mp (hZ (restrictCocycle_mem W z₁ x))) a
  rw [restrictCocycle_apply, restrictCocycle_apply, ha, W.smul_def, W.proj_incl, one_smul]
  change restrictCocycle W z₁ x = a⁻¹ * restrictCocycle W z₁ x * a
  rw [mul_assoc, ← hc, inv_mul_cancel_left]

/-- The restriction `H¹(u → W, Z → G) → Hom(u, Z)^Γ` of Kaletha (3.4), for `Z` central and
Galois stable. -/
def restriction : RigidH1 W G Z → InvariantHom F K Z :=
  Quotient.lift (fun z => ⟨restrictCocycle W z, isAlgebraicHom_restrictCocycle W z,
      restrictCocycle_mem W z, restrictCocycle_smul W hZ hZσ z⟩)
    fun _ _ h => Subtype.ext (restrictCocycle_congr W hZ h)

variable {G' : Type w} [Group G'] [MulDistribMulAction (K ≃ₐ[F] K) G'] {Z' : Subgroup G'}

/-- The map on rigid cocycles induced by a Galois-equivariant homomorphism carrying `Z` into
`Z'`. -/
def mapRigidCocycle (f : G →* G') (hf : ∀ (σ : K ≃ₐ[F] K) (g : G), f (σ • g) = σ • f g)
    (hfZ : ∀ g ∈ Z, f g ∈ Z') (z : RigidCocycle W G Z) : RigidCocycle W G' Z' :=
  ⟨LocalDuality.mapCocycle f (fun w g => hf (W.proj w) g) z.val, by
    obtain ⟨hlc, φ, ⟨i, ψ, hψ⟩, hZφ, hz⟩ := z.property
    refine ⟨hlc.comp f, f.comp φ, ⟨i, f.comp ψ, by rw [hψ]; rfl⟩, fun x => hfZ _ (hZφ x),
      fun x => ?_⟩
    change f (z.val.val (W.incl x)) = f (φ x)
    rw [hz]⟩

/-- Functoriality of `H¹(u → W, Z → G)` in `[Z → G]` (Kaletha §3.2). -/
def RigidH1.map (f : G →* G') (hf : ∀ (σ : K ≃ₐ[F] K) (g : G), f (σ • g) = σ • f g)
    (hfZ : ∀ g ∈ Z, f g ∈ Z') : RigidH1 W G Z → RigidH1 W G' Z' :=
  Quotient.lift (fun z => RigidH1.mk W (mapRigidCocycle W f hf hfZ z)) fun z₁ z₂ h => by
    obtain ⟨a, ha⟩ := h
    refine Quotient.sound ⟨f a, fun w => ?_⟩
    change f (z₂.val.val w) = (f a)⁻¹ * f (z₁.val.val w) * W.proj w • f a
    rw [ha, map_mul, map_mul, map_inv, W.smul_def, hf]

/-- Two elements of `W` with the same image in `Γ` have the same value under `q ∘ z` when `q`
kills `Z`. -/
theorem quotient_cocycle_congr {Q : Type w} [Group Q] (q : G →* Q) (hq : ∀ g ∈ Z, q g = 1)
    (z : RigidCocycle W G Z) {v w : W.carrier} (h : W.proj v = W.proj w) :
    q (z.val.val v) = q (z.val.val w) := by
  have hker : v * w⁻¹ ∈ W.incl.range := by
    rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨y, hy⟩ := hker
  have hv : v = W.incl y * w := by rw [hy, inv_mul_cancel_right]
  rw [hv, z.val.property, map_mul, W.smul_def, W.proj_incl, one_smul]
  change q (restrictCocycle W z y) * q (z.val.val w) = q (z.val.val w)
  rw [hq _ (restrictCocycle_mem W z y), one_mul]

/-- The Galois cocycle `σ ↦ q(z(s(σ)))` for a section `s` of `W → Γ`, where `q` kills `Z`. -/
def quotientCocycle {Q : Type w} [Group Q] [MulDistribMulAction (K ≃ₐ[F] K) Q] (q : G →* Q)
    (hq : ∀ g ∈ Z, q g = 1) (hqσ : ∀ (σ : K ≃ₐ[F] K) (g : G), q (σ • g) = σ • q g)
    (z : RigidCocycle W G Z) : Cocycle (K ≃ₐ[F] K) Q :=
  ⟨fun σ => q (z.val.val (Function.surjInv W.surjective_proj σ)), fun σ τ => by
    dsimp only
    have hs : ∀ ρ, W.proj (Function.surjInv W.surjective_proj ρ) = ρ :=
      Function.surjInv_eq W.surjective_proj
    rw [quotient_cocycle_congr W q hq z (v := Function.surjInv W.surjective_proj (σ * τ))
      (w := Function.surjInv W.surjective_proj σ * Function.surjInv W.surjective_proj τ)
      (by rw [map_mul, hs, hs, hs]), z.val.property, map_mul, W.smul_def, hqσ, hs]⟩

/-- The map `a : H¹(u → W, Z → G) → H¹(Γ, G/Z)` of Kaletha, Proposition 3.6, for a
Galois-equivariant homomorphism `q` killing `Z` (in the application, the quotient map on
`K`-points). -/
def toQuotientH1 {Q : Type w} [Group Q] [MulDistribMulAction (K ≃ₐ[F] K) Q] (q : G →* Q)
    (hq : ∀ g ∈ Z, q g = 1) (hqσ : ∀ (σ : K ≃ₐ[F] K) (g : G), q (σ • g) = σ • q g) :
    RigidH1 W G Z → H1 (K ≃ₐ[F] K) Q :=
  Quotient.lift (fun z => Quotient.mk _ (quotientCocycle W q hq hqσ z)) fun z₁ z₂ h => by
    obtain ⟨a, ha⟩ := h
    refine Quotient.sound ⟨q a, fun σ => ?_⟩
    change q (z₂.val.val _) = (q a)⁻¹ * q (z₁.val.val _) * σ • q a
    rw [ha, map_mul, map_mul, map_inv, W.smul_def, hqσ, Function.surjInv_eq W.surjective_proj]

end Generic

section Scheme

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable (K)

/-- The `K`-points of the image of `z : Z → G`, a subgroup of `G(K)`. -/
def pointSubgroup {Z G : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G) :
    Subgroup (G.affinePoints (CommAlgCat.of F K)) :=
  (Z.affinePointsTarget z (CommAlgCat.of F K)).range

variable {K}

/-- `H¹(u → W, Z → G)` for actual group schemes `Z → G` over `F`, on `K`-points. -/
abbrev SchemeRigidH1 (W : UExtension F K) {Z G : GroupScheme (Spec (CommRingCat.of F))}
    (z : Z ⟶ G) :=
  RigidH1 W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z)

omit [IsGalois F K] in
theorem affinePointsTarget_smul {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (σ : K ≃ₐ[F] K) (x : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointsTarget f (CommAlgCat.of F K) (σ • x) =
      σ • G.affinePointsTarget f (CommAlgCat.of F K) x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

omit [IsGalois F K] in
theorem smul_mem_pointSubgroup {Z G : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G)
    (σ : K ≃ₐ[F] K) (g : G.affinePoints (CommAlgCat.of F K)) (hg : g ∈ pointSubgroup K z) :
    σ • g ∈ pointSubgroup K z := by
  obtain ⟨x, rfl⟩ := hg
  exact ⟨σ • x, affinePointsTarget_smul z σ x⟩

/-- The inflation `H¹(F, G) → H¹(u → W, Z → G)` for group schemes. -/
def schemeInflation (W : UExtension F K) {Z G : GroupScheme (Spec (CommRingCat.of F))}
    (z : Z ⟶ G) : LocalDuality.SchemeH1 F K G → SchemeRigidH1 W z :=
  inflation W

/-- The map on `H¹(u → W, Z → G)` induced by a morphism `[Z → G] → [Z' → G']`, i.e. a
homomorphism `f : G → G'` with `g : Z → Z'` and `z ≫ f = g ≫ z'`. -/
def schemeMap (W : UExtension F K) {Z G Z' G' : GroupScheme (Spec (CommRingCat.of F))}
    (z : Z ⟶ G) (z' : Z' ⟶ G') (f : G ⟶ G') (g : Z ⟶ Z') (h : z ≫ f = g ≫ z') :
    SchemeRigidH1 W z → SchemeRigidH1 W z' :=
  RigidH1.map W (G.affinePointsTarget f (CommAlgCat.of F K)) (affinePointsTarget_smul f)
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨Z.affinePointsTarget g (CommAlgCat.of F K) x, ?_⟩
      have hh : z.hom.hom ≫ f.hom.hom = g.hom.hom ≫ z'.hom.hom :=
        congrArg (fun φ => φ.hom.hom) h
      change (x ≫ g.hom.hom) ≫ z'.hom.hom = (x ≫ z.hom.hom) ≫ f.hom.hom
      rw [Category.assoc, Category.assoc, hh])

omit [IsGalois F K] in
theorem pointSubgroup_le_center {Z G : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
    (hz : IsCentral z) :
    pointSubgroup K z ≤ Subgroup.center (G.affinePoints (CommAlgCat.of F K)) := by
  rintro _ ⟨x, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  exact (commute_of_mem_center (hz _ x) g).eq.symm

/-- The restriction `H¹(u → W, Z → G) → Hom(u, Z)^Γ` for a central `z : Z → G`. -/
def schemeRestriction (W : UExtension F K) {Z G : GroupScheme (Spec (CommRingCat.of F))}
    {z : Z ⟶ G} (hz : IsCentral z) : SchemeRigidH1 W z → InvariantHom F K (pointSubgroup K z) :=
  restriction W (pointSubgroup_le_center hz) (smul_mem_pointSubgroup z)

/-- The map `H¹(u → W, Z → G) → H¹(Γ, Ḡ)` for a homomorphism `q : G → Ḡ` of group schemes
that kills `Z` on `K`-points (in the application `Ḡ = G/Z`, Kaletha Proposition 3.6). -/
def schemeToQuotient (W : UExtension F K) {Z G Q : GroupScheme (Spec (CommRingCat.of F))}
    (z : Z ⟶ G) (q : G ⟶ Q)
    (hq : ∀ x : Z.affinePoints (CommAlgCat.of F K),
      G.affinePointsTarget q (CommAlgCat.of F K) (Z.affinePointsTarget z (CommAlgCat.of F K) x) =
        1) :
    SchemeRigidH1 W z → H1 (K ≃ₐ[F] K) (Q.affinePoints (CommAlgCat.of F K)) :=
  toQuotientH1 W (G.affinePointsTarget q (CommAlgCat.of F K))
    (by rintro _ ⟨x, rfl⟩; exact hq x) (affinePointsTarget_smul q)

end Scheme

end Langlands.Endoscopy.Rigid
