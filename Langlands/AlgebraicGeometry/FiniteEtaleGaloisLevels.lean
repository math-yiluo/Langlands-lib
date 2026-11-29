import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Basic
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Connected
import WeilConjectures.AlgebraicGeometry.IdempotentBasicOpen
import WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier
import Langlands.RingTheory.ConnectedGaloisTrace
import Langlands.Cohomology.ArtinSchreierContinuousVanishing

/-!
# Galois levels of the étale fundamental group of a connected affine scheme

For a connected scheme `Z` with geometric point `z`, each pointed Galois object `A` of the
category of finite étale `Z`-schemes gives a finite quotient `π₁(Z, z) → (Aut A)ᵐᵒᵖ`, whose
kernel is the stabilizer of the point of `A`; the group `(Aut A)ᵐᵒᵖ` acts on the ring of global
sections of `A`. When `Z` is affine of characteristic `p`, these levels satisfy the hypotheses of
the Artin–Schreier descent, and the continuous `𝔽_p`-cohomology of `π₁(Z, z)` vanishes in
degrees `≥ 2` (Katz 1986, Lemma (1.4.3), p. 79).
-/

noncomputable section

universe u

open CategoryTheory PreGaloisCategory AlgebraicGeometry Polynomial

namespace Langlands.FiniteEtaleGalois

/-- On a connected scheme the only idempotent global sections are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem (X : Scheme.{u}) [ConnectedSpace X]
    {e : Γ(X, ⊤)} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases isClopen_iff.1 (Scheme.isClopen_basicOpen_of_isIdempotentElem he) with h | h
  · left
    refine Scheme.eq_of_basicOpen_eq_of_isIdempotentElem he IsIdempotentElem.zero ?_
    rw [Scheme.basicOpen_zero]
    exact TopologicalSpace.Opens.ext (by simpa using h)
  · right
    refine Scheme.eq_of_basicOpen_eq_of_isIdempotentElem he IsIdempotentElem.one ?_
    rw [Scheme.basicOpen_one]
    exact TopologicalSpace.Opens.ext (by simpa using h)

section Action

variable {Y : Scheme.{u}}

/-- The ring automorphism of `Γ(P, ⊤)` induced by an automorphism `σ` of a finite étale
`Y`-scheme `P`: pullback of functions along `σ`. -/
def autRingEquiv {P : Y.FiniteEtale} (σ : Aut P) : Γ(P.obj.left, ⊤) ≃+* Γ(P.obj.left, ⊤) :=
  RingEquiv.ofRingHom σ.asIso.hom.hom.left.appTop.hom σ.asIso.inv.hom.left.appTop.hom
    (by
      ext b
      change (σ.asIso.hom ≫ σ.asIso.inv).hom.left.appTop b = b
      rw [Iso.hom_inv_id]
      rfl)
    (by
      ext b
      change (σ.asIso.inv ≫ σ.asIso.hom).hom.left.appTop b = b
      rw [Iso.inv_hom_id]
      rfl)

lemma autRingEquiv_apply {P : Y.FiniteEtale} (σ : Aut P) (b : Γ(P.obj.left, ⊤)) :
    autRingEquiv σ b = σ.asIso.hom.hom.left.appTop b :=
  rfl

/-- `σ ↦ σ^*` as a homomorphism from the opposite of the automorphism group of a finite étale
`Y`-scheme `P` to the ring automorphisms of `Γ(P, ⊤)`. -/
def autRingHom (P : Y.FiniteEtale) : (Aut P)ᵐᵒᵖ →* RingAut Γ(P.obj.left, ⊤) where
  toFun σ := autRingEquiv σ.unop
  map_one' := by
    ext b
    rfl
  map_mul' σ τ := by
    ext b
    rfl

/-- The action of `(Aut P)ᵐᵒᵖ` on the global sections of a finite étale `Y`-scheme `P`, by
`op σ • b = σ^* b`. -/
abbrev mulSemiringAction (P : Y.FiniteEtale) :
    MulSemiringAction (Aut P)ᵐᵒᵖ Γ(P.obj.left, ⊤) :=
  MulSemiringAction.compHom _ (autRingHom P)

attribute [local instance] mulSemiringAction

lemma smul_def {P : Y.FiniteEtale} (σ : (Aut P)ᵐᵒᵖ) (b : Γ(P.obj.left, ⊤)) :
    σ • b = σ.unop.asIso.hom.hom.left.appTop b :=
  rfl

/-- The pullback of functions along the structure morphism of a finite étale `Y`-scheme `P`. -/
def structureRingHom (P : Y.FiniteEtale) : Γ(Y, ⊤) →+* Γ(P.obj.left, ⊤) :=
  P.obj.hom.appTop.hom

lemma structureRingHom_apply (P : Y.FiniteEtale) (r : Γ(Y, ⊤)) :
    structureRingHom P r = P.obj.hom.appTop r :=
  rfl

/-- Automorphisms of a finite étale `Y`-scheme fix the functions pulled back from `Y`. -/
lemma smul_structureRingHom {P : Y.FiniteEtale} (σ : (Aut P)ᵐᵒᵖ) (r : Γ(Y, ⊤)) :
    σ • structureRingHom P r = structureRingHom P r := by
  rw [smul_def, structureRingHom_apply]
  change (σ.unop.asIso.hom.hom.left ≫ P.obj.hom).appTop r = _
  rw [Scheme.FiniteEtale.hom_left_comp]

/-- The total space of a finite étale scheme over an affine scheme is affine. -/
lemma isAffine_left [IsAffine Y] (P : Y.FiniteEtale) : IsAffine P.obj.left := by
  have : IsFinite P.obj.hom := P.property
  have : IsAffine ((Functor.fromPUnit Y).obj P.obj.right) := ‹IsAffine Y›
  exact isAffine_of_isAffineHom P.obj.hom

/-- Over an affine base, the action of `(Aut P)ᵐᵒᵖ` on `Γ(P, ⊤)` is faithful. -/
lemma eq_one_of_smul_eq [IsAffine Y] {P : Y.FiniteEtale} (σ : (Aut P)ᵐᵒᵖ)
    (h : ∀ b : Γ(P.obj.left, ⊤), σ • b = b) : σ = 1 := by
  have := isAffine_left P
  have h1 : σ.unop.asIso.hom.hom.left = 𝟙 _ := by
    refine ext_of_isAffine ?_
    ext b
    exact h b
  have h2 : σ.unop.asIso.hom = 𝟙 P := Scheme.FiniteEtale.hom_ext h1
  have h3 : σ.unop = 1 := by
    have : σ.unop.asIso = Iso.refl P := Iso.ext h2
    exact Aut.isoEquiv.injective this
  rw [← MulOpposite.op_unop σ, h3, MulOpposite.op_one]

lemma nontrivial_of_isConnected [ConnectedSpace Y] (P : Y.FiniteEtale) [IsConnected P] :
    Nontrivial Γ(P.obj.left, ⊤) := by
  have : ConnectedSpace P.obj.left := Scheme.FiniteEtale.connectedSpace_of_isConnected P
  obtain ⟨x⟩ := (inferInstance : Nonempty P.obj.left)
  have : Nonempty (⊤ : P.obj.left.Opens) := ⟨⟨x, trivial⟩⟩
  exact Scheme.component_nontrivial P.obj.left ⊤

/-- A connected finite étale scheme over a scheme of characteristic `p` has characteristic `p`. -/
lemma charP_of_isConnected [ConnectedSpace Y] {p : ℕ} [Fact p.Prime] (hp : (p : Γ(Y, ⊤)) = 0)
    (P : Y.FiniteEtale) [IsConnected P] : CharP Γ(P.obj.left, ⊤) p := by
  have := nontrivial_of_isConnected P
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (structureRingHom P), hp, map_zero]

/-- **Trace one.** For a connected finite étale scheme `P` over a connected affine scheme `Y`,
some `t ∈ Γ(P, ⊤)` has `∑ σ, σ^* t = 1`, the sum over all automorphisms of `P`. -/
lemma exists_sum_smul_eq_one_of_isConnected [IsAffine Y] [ConnectedSpace Y] (P : Y.FiniteEtale)
    [IsConnected P] [Fintype (Aut P)ᵐᵒᵖ] :
    ∃ t : Γ(P.obj.left, ⊤), ∑ σ : (Aut P)ᵐᵒᵖ, σ • t = 1 := by
  have := isAffine_left P
  have : IsAffine ((𝟭 Scheme).obj P.obj.left) := isAffine_left P
  have : IsAffine ((Functor.fromPUnit Y).obj P.obj.right) := ‹IsAffine Y›
  have : ConnectedSpace P.obj.left := Scheme.FiniteEtale.connectedSpace_of_isConnected P
  let _ : Algebra Γ(Y, ⊤) Γ(P.obj.left, ⊤) := (structureRingHom P).toAlgebra
  have : Etale P.obj.hom := P.obj.prop
  have hE : (structureRingHom P).Etale :=
    HasRingHomProperty.appTop (P := @Etale) P.obj.hom ‹_›
  have : Algebra.Etale Γ(Y, ⊤) Γ(P.obj.left, ⊤) := RingHom.etale_algebraMap.1 hE
  have : SMulCommClass (Aut P)ᵐᵒᵖ Γ(Y, ⊤) Γ(P.obj.left, ⊤) := ⟨fun σ r b => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', RingHom.algebraMap_toAlgebra,
      smul_structureRingHom]⟩
  exact ConnectedRing.exists_sum_smul_eq_one (R := Γ(Y, ⊤)) eq_one_of_smul_eq
    (fun e he => eq_zero_or_eq_one_of_isIdempotentElem P.obj.left he)

end Action

section ArtinSchreier

/-- If `φ t = r ^ p - r` for a ring map `φ : Γ(U, ⊤) ⟶ R`, then `t` has the Artin–Schreier root
`r` on the base change of `Spec R ⟶ Spec Γ(U, ⊤)` along `U ⟶ Spec Γ(U, ⊤)`. -/
lemma pow_sub_pullback_snd_appTop {U : Scheme.{u}} {R : CommRingCat.{u}} (φ : Γ(U, ⊤) ⟶ R)
    {p : ℕ} {t : Γ(U, ⊤)} {r : R} (h : φ t = r ^ p - r) :
    (Limits.pullback.snd U.toSpecΓ (Spec.map φ)).appTop ((Scheme.ΓSpecIso R).inv r) ^ p -
        (Limits.pullback.snd U.toSpecΓ (Spec.map φ)).appTop ((Scheme.ΓSpecIso R).inv r) =
      (Limits.pullback.fst U.toSpecΓ (Spec.map φ)).appTop t := by
  rw [Scheme.pullback_fst_toSpecΓ_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, h,
    map_sub, map_pow, map_sub, map_pow]

/-- **Finite Artin–Schreier covers.** On a scheme `U` with `p = 0` in `Γ(U, ⊤)`, every
`t ∈ Γ(U, ⊤)` becomes of the form `ω ^ p - ω` after pullback along the finite, étale and
surjective base change of `Spec Γ(U, ⊤)[y]/(yᵖ - y - t) ⟶ Spec Γ(U, ⊤)` along
`U ⟶ Spec Γ(U, ⊤)`. -/
theorem exists_finite_etale_surjective_pow_sub_eq {U : Scheme.{u}} {p : ℕ}
    (hp : p.Prime) (h : (p : Γ(U, ⊤)) = 0) (t : Γ(U, ⊤)) :
    ∃ (V : Scheme.{u}) (f : V ⟶ U), IsFinite f ∧ Etale f ∧ Surjective f ∧
      ∃ ω : Γ(V, ⊤), ω ^ p - ω = f.appTop t := by
  let φ : Γ(U, ⊤) ⟶ CommRingCat.of (AdjoinRoot (X ^ p - X - C t)) :=
    CommRingCat.ofHom (algebraMap _ _)
  have : Etale (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_equiv (Scheme.standardEtalePairArtinSchreierRingEquiv hp h t))
  have hmonic := (Scheme.standardEtalePairArtinSchreier hp h t).monic_f
  have : IsFinite (Spec.map φ) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 hmonic.finite_adjoinRoot
  have hdeg : (X ^ p - X - C t : Γ(U, ⊤)[X]).degree ≠ 0 := by
    nontriviality Γ(U, ⊤)
    have : (X ^ p - X - C t : Γ(U, ⊤)[X]) = X ^ p - (X + C t) := by ring
    rw [this, degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast hp.ne_zero
    · rw [degree_X_pow, degree_X_add_C]
      exact_mod_cast hp.one_lt
  have : Surjective (Spec.map φ) :=
    ((flat_and_surjective_SpecMap_iff φ).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr
      (AdjoinRoot.faithfullyFlat_of_monic hmonic hdeg))).2
  have hφ : φ t = AdjoinRoot.root (X ^ p - X - C t) ^ p - AdjoinRoot.root (X ^ p - X - C t) := by
    have := AdjoinRoot.eval₂_root (X ^ p - X - C t)
    rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, sub_eq_zero] at this
    exact this.symm
  exact ⟨_, Limits.pullback.fst U.toSpecΓ (Spec.map φ), inferInstance, inferInstance,
    inferInstance, _, pow_sub_pullback_snd_appTop φ hφ⟩

end ArtinSchreier

section Levels

variable {Z : Scheme.{u}} [ConnectedSpace Z] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ Z)

open Scheme.FiniteEtale

attribute [local instance] mulSemiringAction

/-- The discrete group `ℤ/p`, lifted to the universe `u + 1`, is a topological `ℤ/p`-module. -/
local instance continuousSMul_zmod_ulift'' {p : ℕ} :
    ContinuousSMul (ZMod p) (ULift.{u + 1} (ZMod p)) :=
  ⟨continuous_of_discreteTopology⟩

/-- The finite quotient `π₁(Z, z) ⟶ (Aut A)ᵐᵒᵖ` of the fundamental group `π₁(Z, z) = Aut (fiber z)`
given by a pointed Galois object `A`. -/
def levelHom (A : PointedGaloisObject (fiber z)) : Aut (fiber z) →* (Aut A.obj)ᵐᵒᵖ :=
  (MonoidHom.op (AutGalois.π (fiber z) A)).comp (autMulEquivAutGalois (fiber z)).toMonoidHom

lemma fiber_map_levelHom (A : PointedGaloisObject (fiber z)) (σ : Aut (fiber z)) :
    (fiber z).map (levelHom z A σ).unop.asIso.hom A.pt = σ • A.pt :=
  autMulEquivAutGalois_π (fiber z) σ A.obj A.pt

lemma levelHom_surjective (A : PointedGaloisObject (fiber z)) :
    Function.Surjective (levelHom z A) := by
  intro τ
  obtain ⟨x, hx⟩ := AutGalois.π_surjective (fiber z) A τ.unop
  refine ⟨(autMulEquivAutGalois (fiber z)).symm (MulOpposite.op x), ?_⟩
  change MulOpposite.op (AutGalois.π (fiber z) A
    (autMulEquivAutGalois (fiber z) ((autMulEquivAutGalois (fiber z)).symm
      (MulOpposite.op x))).unop) = τ
  rw [MulEquiv.apply_symm_apply, MulOpposite.unop_op, hx, MulOpposite.op_unop]

/-- The kernel of `levelHom z A` is the stabilizer of the point of `A`. -/
lemma mem_ker_levelHom (A : PointedGaloisObject (fiber z)) (σ : Aut (fiber z)) :
    σ ∈ (levelHom z A).ker ↔ σ ∈ MulAction.stabilizer (Aut (fiber z)) A.pt := by
  rw [MonoidHom.mem_ker, MulAction.mem_stabilizer_iff, ← fiber_map_levelHom]
  have h1 : (fiber z).map (1 : Aut A.obj).asIso.hom A.pt = A.pt := by
    simp
    rfl
  constructor
  · intro h
    rw [h, MulOpposite.unop_one]
    exact h1
  · intro h
    rw [← MulOpposite.unop_inj, MulOpposite.unop_one]
    apply evaluation_aut_injective_of_isConnected (fiber z) A.obj A.pt
    exact h.trans h1.symm

lemma isOpen_ker_levelHom (A : PointedGaloisObject (fiber z)) :
    IsOpen ((levelHom z A).ker : Set (Aut (fiber z))) := by
  have : ((levelHom z A).ker : Set (Aut (fiber z))) =
      MulAction.stabilizer (Aut (fiber z)) A.pt := by
    ext σ
    exact mem_ker_levelHom z A σ
  rw [this]
  exact stabilizer_isOpen (Aut (fiber z)) A.pt

lemma exists_ker_levelHom_le (U : OpenNormalSubgroup (Aut (fiber z))) :
    ∃ A, (levelHom z A).ker ≤ U.toSubgroup := by
  have hU : (U.toSubgroup : Set (Aut (fiber z))) ∈ nhds 1 :=
    U.toOpenSubgroup.isOpen.mem_nhds U.toSubgroup.one_mem
  obtain ⟨A, -, hA⟩ := (nhds_one_has_basis_stabilizers (fiber z)).mem_iff.1 hU
  exact ⟨A, fun σ hσ => hA ((mem_ker_levelHom z A σ).1 hσ)⟩

variable [IsAffine Z]

/-- **Artin–Schreier roots at a higher level.** Every function `b` on a pointed Galois object `A`
becomes of the form `r ^ p - r` after pullback along a morphism of pointed Galois objects
`A' ⟶ A`, compatibly with the actions of `π₁(Z, z)`. -/
theorem exists_level_root {p : ℕ} [Fact p.Prime] (hp : (p : Γ(Z, ⊤)) = 0)
    (A : PointedGaloisObject (fiber z)) (b : Γ(A.obj.obj.left, ⊤)) :
    ∃ A' : PointedGaloisObject (fiber z), (levelHom z A').ker ≤ (levelHom z A).ker ∧
      ∃ f : Γ(A.obj.obj.left, ⊤) →+* Γ(A'.obj.obj.left, ⊤),
        (∀ σ b', f (levelHom z A σ • b') = levelHom z A' σ • f b') ∧
        ∃ r, r ^ p - r = f b := by
  have := isAffine_left A.obj
  have hpA : (p : Γ(A.obj.obj.left, ⊤)) = 0 := by
    rw [← map_natCast (structureRingHom A.obj), hp, map_zero]
  obtain ⟨V, g, hfin, het, hsurj, ω, hω⟩ :=
    exists_finite_etale_surjective_pow_sub_eq (Fact.out : p.Prime) hpA b
  have key : ∀ {W : Scheme.{u}} (m : W ⟶ V), m.appTop ω ^ p - m.appTop ω = (m ≫ g).appTop b :=
    fun m => by
      rw [← map_pow, ← map_sub, hω]
      rfl
  let P' : Z.FiniteEtale := ⟨MorphismProperty.Over.mk ⊤ (g ≫ A.obj.obj.hom) (by
      have : Etale A.obj.obj.hom := A.obj.obj.prop
      infer_instance), by
      have : IsFinite A.obj.obj.hom := A.obj.property
      exact inferInstanceAs (IsFinite (g ≫ A.obj.obj.hom))⟩
  let π' : P' ⟶ A.obj := ObjectProperty.homMk (MorphismProperty.Over.homMk g rfl trivial)
  obtain ⟨a', ha'⟩ := surjective_fiber_map_of_surjective z π' g.surjective A.pt
  obtain ⟨B, h, c, hB, hc⟩ := exists_hom_from_galois_of_fiber (fiber z) P' a'
  let A' : PointedGaloisObject (fiber z) := ⟨B, c, hB⟩
  let k : A'.obj ⟶ A.obj := h ≫ π'
  have hk : (fiber z).map k A'.pt = A.pt := by
    change (fiber z).map π' ((fiber z).map h c) = A.pt
    rw [hc, ha']
  have hcomm : ∀ σ : Aut (fiber z),
      (levelHom z A' σ).unop.asIso.hom ≫ k = k ≫ (levelHom z A σ).unop.asIso.hom := by
    intro σ
    apply evaluation_injective_of_isConnected (fiber z) A'.obj A.obj A'.pt
    change (fiber z).map k ((fiber z).map (levelHom z A' σ).unop.asIso.hom A'.pt) =
      (fiber z).map (levelHom z A σ).unop.asIso.hom ((fiber z).map k A'.pt)
    rw [fiber_map_levelHom, hk, fiber_map_levelHom, ← mulAction_naturality, hk]
  refine ⟨A', fun σ hσ => ?_, k.hom.left.appTop.hom, fun σ b' => ?_, h.hom.left.appTop ω, ?_⟩
  · rw [mem_ker_levelHom, MulAction.mem_stabilizer_iff] at hσ ⊢
    rw [← hk, mulAction_naturality, hσ]
  · have e := congrArg (fun φ : A'.obj ⟶ A.obj => φ.hom.left.appTop b') (hcomm σ)
    exact e.symm
  · exact key h.hom.left

/-- **Vanishing of `H^(n+2)(π₁(Z, z), 𝔽_p)`** for a connected affine scheme `Z` of
characteristic `p` (Katz 1986, Lemma (1.4.3), p. 79; Serre, *Galois Cohomology*, II.2.2,
Proposition 3). -/
theorem subsingleton_continuousCohomology_fiber {p : ℕ} [Fact p.Prime] (hp : (p : Γ(Z, ⊤)) = 0)
    (n : ℕ) :
    Subsingleton (continuousCohomology.{0, u + 1, 0} (n + 2) (TopRep.of
      (ContRepresentation.trivial (ZMod p) (Aut (fiber z)) (ULift.{u + 1} (ZMod p))))) := by
  have : ∀ A : PointedGaloisObject (fiber z), Fintype (Aut A.obj)ᵐᵒᵖ := fun A =>
    have : Fintype (Aut A.obj) := Fintype.ofFinite _
    Fintype.ofEquiv (Aut A.obj) MulOpposite.opEquiv
  have : ∀ A : PointedGaloisObject (fiber z), CharP Γ(A.obj.obj.left, ⊤) p :=
    fun A => charP_of_isConnected hp A.obj
  exact HomogeneousCochain.subsingleton_continuousCohomology_of_artinSchreier
    (q := levelHom z) (B := fun A => Γ(A.obj.obj.left, ⊤))
    (levelHom_surjective z) (fun A => exists_sum_smul_eq_one_of_isConnected A.obj)
    (fun A b hb => by
      have := Scheme.FiniteEtale.connectedSpace_of_isConnected A.obj
      exact ConnectedRing.exists_castHom_eq_of_pow_eq_self
        (fun e he => eq_zero_or_eq_one_of_isIdempotentElem _ he) hb)
    (fun A b => exists_level_root z hp A b) (isOpen_ker_levelHom z) (exists_ker_levelHom_le z) n

end Levels

end Langlands.FiniteEtaleGalois
