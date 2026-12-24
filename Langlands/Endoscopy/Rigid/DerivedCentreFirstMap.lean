import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Rigid.SplitTorusVanishingProof
import Langlands.Endoscopy.Rigid.LevelProjSepClosedProof
import Langlands.Endoscopy.Rigid.TorusRestrictionUnique
import Langlands.Endoscopy.Rigid.TateNakayama
import Langlands.GroupScheme.Torus.MaximalSelfCentralizingDescent
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.ComponentGaloisContinuityProof

/-! # The map `H¹(u → W, Z → G) → H¹(Γ, G/Z)` for the centre `Z` of the derived subgroup -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid

open GroupScheme TwistedConjugacy ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

section Points

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

set_option maxHeartbeats 1000000 in
open scoped _root_.Topology in
/-- The Galois orbit map of a `K`-point of a smooth affine group scheme is locally constant:
the point is fixed by the fixing subgroup of a finite intermediate field. -/
theorem isLocallyConstant_smul_affinePoint (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (g : G.affinePoints (CommAlgCat.of F K)) :
    IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • g) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F G K g)
  have hnear : {τ : K ≃ₐ[F] K | τ • g = g} ∈ 𝓝 1 := by
    refine (krullTopology_mem_nhds_one_iff F K _).mpr ⟨E, hE, fun τ hτ => ?_⟩
    change GaloisPoint.conjugate F K G τ g = g
    apply (GaloisPoint.coordinates F G K).injective
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix τ hτ PUnit.unit) a
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hcont : Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Filter.Tendsto (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto σ
  have he : ∀ᶠ τ in 𝓝 σ, (σ⁻¹ * τ) • g = g := ht hnear
  refine he.mono fun τ hτ => ?_
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) hτ

end Points

section Pullback

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] (W : UExtension F K)
  {G G' : Type*} [Group G] [Group G'] [MulDistribMulAction (K ≃ₐ[F] K) G]
  [MulDistribMulAction (K ≃ₐ[F] K) G'] {Z : Subgroup G} {Z' : Subgroup G'}

/-- Let `f : G' → G` be an injective equivariant homomorphism carrying `Z'` into the central
subgroup `Z`. If a rigid cocycle `z` of `G` becomes, after conjugation by `g ∈ G`, a cocycle with
values in the image of `f`, and its restriction to `u` takes values in `f(Z')`, then `z` is
cohomologous to the image of a rigid cocycle of `G'`. -/
theorem exists_rigidCocycle_conj_of_range (f : G' →* G) (hf : Function.Injective f)
    (hfσ : ∀ (σ : K ≃ₐ[F] K) (g : G'), f (σ • g) = σ • f g) (hfZ : ∀ g ∈ Z', f g ∈ Z)
    (hU : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (hZc : Z ≤ Subgroup.center G) (z : RigidCocycle W G Z) (g : G)
    (hg : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g)
    (hz : ∀ w, g⁻¹ * z.val.val w * w • g ∈ f.range)
    (hZ : ∀ x, ∃ y ∈ Z', f y = z.val.val (W.incl x)) :
    ∃ z' : RigidCocycle W G' Z', rigidSetoid W G Z z (mapRigidCocycle W f hfσ hfZ z') := by
  classical
  obtain ⟨hlc, φ, ⟨i, ψ, hψ⟩, hZφ, hφ⟩ := z.property
  let lift : G → G' := Function.invFun f
  have hlift : ∀ h ∈ f.range, f (lift h) = h := fun h hh =>
    Function.invFun_eq (MonoidHom.mem_range.mp hh)
  let c : W.carrier → G' := fun w => lift (g⁻¹ * z.val.val w * w • g)
  have hc : ∀ w, f (c w) = g⁻¹ * z.val.val w * w • g := fun w => hlift _ (hz w)
  have hcoc : ∀ v w, c (v * w) = c v * v • c w := by
    intro v w
    apply hf
    rw [map_mul, W.smul_def, hfσ, ← W.smul_def, hc, hc, hc, z.val.property]
    simp only [smul_mul', smul_inv', mul_smul]
    group
  have hψr : ∀ y, ψ y ∈ f.range := by
    intro y
    obtain ⟨x, rfl⟩ := hU i y
    obtain ⟨y', -, hy'⟩ := hZ x
    exact ⟨y', by rw [hy', hφ, hψ, MonoidHom.comp_apply]⟩
  let ψ' : LevelU i →* G' :=
    { toFun := fun y => lift (ψ y)
      map_one' := hf (by rw [hlift _ (hψr 1), map_one, map_one])
      map_mul' := fun y y' => hf (by
        rw [hlift _ (hψr (y * y')), map_mul f, hlift _ (hψr y), hlift _ (hψr y'), map_mul]) }
  have hψ' : ∀ x, f (ψ'.comp (levelProj i) x) = z.val.val (W.incl x) := by
    intro x
    change f (lift (ψ (levelProj i x))) = _
    rw [hlift _ (hψr _), hφ, hψ, MonoidHom.comp_apply]
  have hrestr : ∀ x, c (W.incl x) = ψ'.comp (levelProj i) x := by
    intro x
    apply hf
    rw [hc, hψ', W.smul_def, W.proj_incl, one_smul, hφ]
    have hcomm := Subgroup.mem_center_iff.mp (hZc (hZφ x)) g
    rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
  have hmem : ∀ x, ψ'.comp (levelProj i) x ∈ Z' := by
    intro x
    obtain ⟨y, hy, hfy⟩ := hZ x
    have : ψ'.comp (levelProj i) x = y := hf (by rw [hψ', hfy])
    rw [this]
    exact hy
  have hclc : IsLocallyConstant c := by
    have h1 : IsLocallyConstant fun w : W.carrier => W.proj w • g :=
      hg.comp_continuous W.continuous_proj
    exact (((IsLocallyConstant.const g⁻¹).mul hlc).mul h1).comp lift
  refine ⟨⟨⟨c, hcoc⟩, hclc, ψ'.comp (levelProj i), ⟨i, ψ', rfl⟩, hmem, hrestr⟩, g, fun w => ?_⟩
  change f (c w) = g⁻¹ * z.val.val w * w • g
  exact hc w

omit [MulDistribMulAction (K ≃ₐ[F] K) G] in
/-- For algebraic homomorphisms `φ₁, φ₂ : u → G` with values in a central subgroup `Z`, the
pointwise quotient `φ₁⁻¹ φ₂` is an algebraic homomorphism, when the level projections are
surjective (so that the factorizations through the levels also take central values). -/
theorem exists_isAlgebraicHom_inv_mul
    (hU : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (hZc : Z ≤ Subgroup.center G) {φ₁ φ₂ : U F K →* G} (h₁ : IsAlgebraicHom φ₁)
    (h₂ : IsAlgebraicHom φ₂) (hZ₁ : ∀ x, φ₁ x ∈ Z) :
    ∃ φ : U F K →* G, IsAlgebraicHom φ ∧ ∀ x, φ x = (φ₁ x)⁻¹ * φ₂ x := by
  obtain ⟨i, ψ₁, rfl⟩ := h₁
  obtain ⟨j, ψ₂, rfl⟩ := h₂
  have hc₁ : ∀ y, ψ₁ y ∈ Subgroup.center G := by
    intro y
    obtain ⟨x, rfl⟩ := hU i y
    exact hZc (hZ₁ x)
  let τ₁ := transitionU (Level.le_sup_left i j)
  let τ₂ := transitionU (Level.le_sup_right i j)
  let χ : LevelU (i.sup j) →* G :=
    { toFun := fun y => (ψ₁ (τ₁ y))⁻¹ * ψ₂ (τ₂ y)
      map_one' := by simp only [map_one, inv_one, one_mul]
      map_mul' := fun y y' => by
        have hc := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hc₁ (τ₁ y')))
          ((ψ₁ (τ₁ y))⁻¹ * ψ₂ (τ₂ y))
        simp only [map_mul, mul_inv_rev]
        calc (ψ₁ (τ₁ y'))⁻¹ * (ψ₁ (τ₁ y))⁻¹ * (ψ₂ (τ₂ y) * ψ₂ (τ₂ y'))
            = (ψ₁ (τ₁ y'))⁻¹ * ((ψ₁ (τ₁ y))⁻¹ * ψ₂ (τ₂ y)) * ψ₂ (τ₂ y') := by group
          _ = (ψ₁ (τ₁ y))⁻¹ * ψ₂ (τ₂ y) * ((ψ₁ (τ₁ y'))⁻¹ * ψ₂ (τ₂ y')) := by
            rw [← hc]; group }
  refine ⟨χ.comp (levelProj (i.sup j)), ⟨i.sup j, χ, rfl⟩, fun x => ?_⟩
  change (ψ₁ (τ₁ (levelProj _ x)))⁻¹ * ψ₂ (τ₂ (levelProj _ x)) =
    (ψ₁ (levelProj i x))⁻¹ * ψ₂ (levelProj j x)
  rw [← levelProj_eq_transitionU, ← levelProj_eq_transitionU]

/-- If two rigid cocycles `z₁, z₂` of `[Z → G]`, with `Z` central, agree modulo `Z` after
conjugating `z₂` by `g`, then `w ↦ z₁(w)⁻¹ g⁻¹ z₂(w) w(g)` is a rigid cocycle with values
in `Z`; its restriction to `u` is `φ₁⁻¹ φ₂`. -/
theorem exists_rigidCocycle_quotient
    (hU : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (hZc : Z ≤ Subgroup.center G) (z₁ z₂ : RigidCocycle W G Z) (g : G)
    (hg : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g)
    (hmem : ∀ w, (z₁.val.val w)⁻¹ * (g⁻¹ * z₂.val.val w * w • g) ∈ Z) :
    ∃ e : RigidCocycle W G Z,
      ∀ w, e.val.val w = (z₁.val.val w)⁻¹ * (g⁻¹ * z₂.val.val w * w • g) := by
  obtain ⟨hlc₁, φ₁, hφ₁, hZφ₁, hz₁⟩ := z₁.property
  obtain ⟨hlc₂, φ₂, hφ₂, hZφ₂, hz₂⟩ := z₂.property
  have hZ₂ : ∀ v w : W.carrier, g⁻¹ * z₂.val.val (v * w) * (v * w) • g =
      (g⁻¹ * z₂.val.val v * v • g) * v • (g⁻¹ * z₂.val.val w * w • g) := by
    intro v w
    rw [z₂.val.property]
    simp only [smul_mul', smul_inv', mul_smul]
    group
  have hcoc : ∀ v w : W.carrier,
      (z₁.val.val (v * w))⁻¹ * (g⁻¹ * z₂.val.val (v * w) * (v * w) • g) =
        (z₁.val.val v)⁻¹ * (g⁻¹ * z₂.val.val v * v • g) *
          v • ((z₁.val.val w)⁻¹ * (g⁻¹ * z₂.val.val w * w • g)) := by
    intro v w
    have hc := Subgroup.mem_center_iff.mp (hZc (hmem v)) (v • z₁.val.val w)⁻¹
    calc (z₁.val.val (v * w))⁻¹ * (g⁻¹ * z₂.val.val (v * w) * (v * w) • g)
        = (v • z₁.val.val w)⁻¹ * ((z₁.val.val v)⁻¹ * (g⁻¹ * z₂.val.val v * v • g)) *
            v • (g⁻¹ * z₂.val.val w * w • g) := by
          rw [z₁.val.property, hZ₂]; group
      _ = (z₁.val.val v)⁻¹ * (g⁻¹ * z₂.val.val v * v • g) * (v • z₁.val.val w)⁻¹ *
            v • (g⁻¹ * z₂.val.val w * w • g) := by rw [hc]
      _ = _ := by rw [smul_mul' v (z₁.val.val w)⁻¹, smul_inv']; group
  have hlc : IsLocallyConstant fun w : W.carrier =>
      (z₁.val.val w)⁻¹ * (g⁻¹ * z₂.val.val w * w • g) := by
    have h1 : IsLocallyConstant fun w : W.carrier => W.proj w • g :=
      hg.comp_continuous W.continuous_proj
    exact hlc₁.inv.mul (((IsLocallyConstant.const g⁻¹).mul hlc₂).mul h1)
  obtain ⟨φ, hφ, hφx⟩ := exists_isAlgebraicHom_inv_mul hU hZc hφ₁ hφ₂ hZφ₁
  refine ⟨⟨⟨_, hcoc⟩, hlc, φ, hφ, fun x => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · rw [hφx]
    exact Z.mul_mem (Z.inv_mem (hZφ₁ x)) (hZφ₂ x)
  · change (z₁.val.val (W.incl x))⁻¹ * (g⁻¹ * z₂.val.val (W.incl x) * W.incl x • g) = φ x
    rw [hφx, hz₁, hz₂, W.smul_def, W.proj_incl, one_smul]
    have hc := Subgroup.mem_center_iff.mp (hZc (hZφ₂ x)) g
    rw [mul_assoc g⁻¹, ← hc, inv_mul_cancel_left]

end Pullback

section FirstMap

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G D Zd Gbar : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {zd : Zd ⟶ D}
  {q : G ⟶ Gbar}

local notation "𝔸" => CommAlgCat.of F K

/-- When `G` has a split maximal torus, a rigid cocycle of `[Z → G]` (with `Z` the centre of the
derived subgroup) that takes values in `Z(K)` after conjugation by some `g ∈ G(K)` is a
coboundary: the conjugated cocycle takes values in `Z(K)`, which lies in the split maximal torus
`T`; there it is a rigid cocycle of `[Z → T]`, which is a coboundary by Kaletha's
Proposition 3.5. -/
theorem derivedCentre_rigid_trivial_of_conj [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd)
    (hsplit : HasSplitMaximalTorus G)
    (z : RigidCocycle W (G.affinePoints 𝔸) (pointSubgroup K (zd ≫ d))) (g : G.affinePoints 𝔸)
    (hg : ∀ w, g⁻¹ * z.val.val w * w • g ∈ pointSubgroup K (zd ≫ d)) :
    RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W _ _) := by
  classical
  have : CharZero F := hinv.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hU : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i) :=
    levelProj_surjective_of_isSepClosed
  obtain ⟨T, i, hTs, hTi⟩ := hsplit
  have := hG.isAffineHom
  have := hG.smooth
  have hclosed : IsClosedSubgroup i := hTi.2.1
  have hcent := hG.isCentral_derivedCentre hd hz
  let zt := relativeMaximalTorusCentralFactor hG.isReductive
    (RelativeTorus.IsTorus.of_isSplitTorus hTs) i hclosed hTi.isFibrewiseMaximalTorus
    (zd ≫ d) hcent
  have hzt : zt ≫ i = zd ≫ d := relativeMaximalTorusCentralFactor_comp _ _ _ _ _ _ _
  have hzt' : zt.hom.hom ≫ i.hom.hom = (zd ≫ d).hom.hom := by rw [← hzt]; rfl
  have : Mono (zd ≫ d).hom.hom := mono_derivedCentre hd hz
  have : Mono zt.hom.hom := by
    have : Mono (zt.hom.hom ≫ i.hom.hom) := by rw [hzt']; infer_instance
    exact mono_of_mono _ i.hom.hom
  have hsub : Subsingleton (SchemeRigidH1 W zt) :=
    splitTorusVanishing F K inv hinv W hW T Zd zt hTs (hG.isFinite_derivedCentre hd hz)
  have : IsClosedImmersion i.hom.hom.left := hclosed
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  let f := GroupScheme.affinePointsTarget T.toGrp i 𝔸
  have hf : Function.Injective f := fun y y' h => (cancel_mono i.hom.hom).mp (by
    rwa [affinePointsTarget_apply, affinePointsTarget_apply] at h)
  have hfz : ∀ y : Zd.affinePoints 𝔸,
      f (Zd.affinePointsTarget zt 𝔸 y) = Zd.affinePointsTarget (zd ≫ d) 𝔸 y := by
    intro y
    change (y ≫ zt.hom.hom) ≫ i.hom.hom = y ≫ (zd ≫ d).hom.hom
    rw [Category.assoc, hzt']
  have hfZ : ∀ y ∈ pointSubgroup K zt, f y ∈ pointSubgroup K (zd ≫ d) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, (hfz y).symm⟩
  have hrange : ∀ w, g⁻¹ * z.val.val w * w • g ∈ f.range := by
    intro w
    obtain ⟨y, hy⟩ := hg w
    exact ⟨Zd.affinePointsTarget zt 𝔸 y, by rw [hfz]; exact hy⟩
  have hZ : ∀ x, ∃ y ∈ pointSubgroup K zt, f y = z.val.val (W.incl x) := by
    intro x
    obtain ⟨-, φ, -, hZφ, hφ⟩ := z.property
    obtain ⟨y, hy⟩ := hZφ x
    exact ⟨_, ⟨y, rfl⟩, by rw [hfz, hy, hφ]⟩
  obtain ⟨z', hz'⟩ := exists_rigidCocycle_conj_of_range W f hf (affinePointsTarget_smul i) hfZ
    hU (pointSubgroup_le_center hcent) z g (isLocallyConstant_smul_affinePoint F K G g) hrange hZ
  have hmk : RigidH1.mk W z' = RigidH1.mk W (trivialRigidCocycle W _ _) :=
    @Subsingleton.elim _ hsub _ _
  have h1 : RigidH1.mk W z =
      RigidH1.mk W (mapRigidCocycle W f (affinePointsTarget_smul i) hfZ z') :=
    Quotient.sound hz'
  change RigidH1.mk W z = _
  rw [h1]
  change RigidH1.map W f (affinePointsTarget_smul i) hfZ (RigidH1.mk W z') = _
  rw [hmk]
  apply Quotient.sound
  refine ⟨1, fun w => ?_⟩
  change (1 : G.affinePoints 𝔸) = 1⁻¹ * f 1 * w • 1
  rw [map_one, inv_one, one_mul, one_mul, smul_one]


/-- When `G` has a split maximal torus, a class of `H¹(u → W, Z → G)` (with `Z` the centre of
the derived subgroup) whose image in `H¹(Γ, Ḡ)` is neutral is itself neutral: after
conjugation by a lift of the trivializing element of `Ḡ(K)` the cocycle takes values in `Z(K)`
(`derivedCentre_rigid_trivial_of_conj`). -/
theorem derivedCentre_first_kernel [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd)
    (hq : Function.Surjective (G.affinePointsTarget q 𝔸))
    (hker : ∀ g : G.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d))
    (hsplit : HasSplitMaximalTorus G) (x : SchemeRigidH1 W (zd ≫ d))
    (hx : schemeToQuotient W (zd ≫ d) q (fun y => (hker _).mpr ⟨y, rfl⟩) x =
      neutral (K ≃ₐ[F] K) (Gbar.affinePoints 𝔸)) :
    x = RigidH1.mk W (trivialRigidCocycle W _ _) := by
  induction x using Quotient.inductionOn with
  | h z => ?_
  obtain ⟨b, hb⟩ := Quotient.exact hx
  obtain ⟨g, rfl⟩ := hq b
  have hkill : ∀ w, G.affinePointsTarget q 𝔸 (g⁻¹ * z.val.val w * w • g) = 1 := by
    intro w
    have hcong : G.affinePointsTarget q 𝔸
        (z.val.val (Function.surjInv W.surjective_proj (W.proj w))) =
          G.affinePointsTarget q 𝔸 (z.val.val w) :=
      quotient_cocycle_congr W (G.affinePointsTarget q 𝔸)
        (by rintro _ ⟨y, rfl⟩; exact (hker _).mpr ⟨y, rfl⟩) z
        (Function.surjInv_eq W.surjective_proj (W.proj w))
    have h : (1 : Gbar.affinePoints 𝔸) = (G.affinePointsTarget q 𝔸 g)⁻¹ *
        G.affinePointsTarget q 𝔸 (z.val.val w) * W.proj w • G.affinePointsTarget q 𝔸 g := by
      rw [← hcong]
      exact hb (W.proj w)
    rw [map_mul, map_mul, map_inv, W.smul_def, affinePointsTarget_smul, ← h]
  exact derivedCentre_rigid_trivial_of_conj hinv W hW hG hd hz hsplit z g
    fun w => (hker _).mp (hkill w)

end FirstMap

end Langlands.Endoscopy.Rigid
