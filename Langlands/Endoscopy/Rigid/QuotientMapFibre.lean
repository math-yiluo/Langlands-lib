import Langlands.Endoscopy.Rigid.CohomologyStatement
import Langlands.Endoscopy.Rigid.InnerTwistStatement
import Langlands.GroupScheme.ComponentGaloisContinuityProof

/-! # The fibre of `H¹(u → W, Z → G) → H¹(Γ, G/Z)` over the neutral class

Kaletha, *Rigid inner forms of real and p-adic groups* (2016), Proposition 3.6: the fibre of
the map `H¹(u → W, Z → G) → H¹(Γ, Ḡ)` over the neutral class is the image of
`H¹(u → W, Z → Z)`. This file proves it under the hypothesis that every projection
`u(K) → u_{E/F,n}(K)` is surjective (`fibre_neutral`), together with two auxiliary facts about
`K`-points of group schemes. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.QuotientMap

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A monomorphism of group schemes is injective on `K`-points. -/
theorem affinePointsTarget_injective {Z G : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G)
    [Mono z.hom.hom] : Function.Injective (Z.affinePointsTarget z (CommAlgCat.of F K)) := by
  intro x y h
  exact (cancel_mono z.hom.hom).mp h

/-- For the Krull topology, the Galois orbit map of a `K`-point is locally constant. -/
theorem smul_isLocallyConstant [IsGalois F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (g : G.affinePoints (CommAlgCat.of F K)) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F G K g)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ho : IsOpen ((fun τ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set (K ≃ₐ[F] K))) :=
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with τ hτ
  have he : GaloisPoint.conjugate F K G (σ⁻¹ * τ) g = g := by
    apply (GaloisPoint.coordinates F G K).injective
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix _ hτ PUnit.unit) a
  have := congrArg (GaloisPoint.conjugate F K G σ) he
  rw [← GaloisPoint.conjugate_mul, mul_inv_cancel_left] at this
  exact this

section Fibre

variable [IsGalois F K] (W : UExtension F K)

/-- The middle column of Kaletha's Proposition 3.6: the fibre of
`H¹(u → W, Z → G) → H¹(Γ, G/Z)` over the neutral class is the image of `H¹(u → W, Z → Z)`,
assuming every projection `u(K) → u_{E/F,n}(K)` is surjective. -/
theorem fibre_neutral {G Z Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G) [Mono z.hom.hom] (hz : IsCentral z)
    (q : G ⟶ Q) (hqs : Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)))
    (hker : ∀ g : G.affinePoints (CommAlgCat.of F K),
      G.affinePointsTarget q (CommAlgCat.of F K) g = 1 ↔ g ∈ pointSubgroup K z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj i)) (x : SchemeRigidH1 W z) :
    schemeToQuotient W z q (fun x => (hker _).mpr ⟨x, rfl⟩) x = neutral _ _ ↔
      x ∈ Set.range (schemeMap W (𝟙 Z) z z (𝟙 Z) (by simp)) := by
  set zK := Z.affinePointsTarget z (CommAlgCat.of F K)
  set qK := G.affinePointsTarget q (CommAlgCat.of F K)
  have hinj : Function.Injective zK := affinePointsTarget_injective z
  have hq : ∀ g ∈ pointSubgroup K z, qK g = 1 := fun g hg => (hker g).mpr hg
  constructor
  · intro hx
    induction x using Quotient.inductionOn with
    | h c =>
    obtain ⟨a, ha⟩ := Quotient.exact hx
    obtain ⟨b, rfl⟩ := hqs a
    have hs : ∀ ρ, W.proj (Function.surjInv W.surjective_proj ρ) = ρ :=
      Function.surjInv_eq W.surjective_proj
    -- the cocycle `w ↦ b⁻¹ c(w) w(b)` has values in `Z(K)`
    have hq1 : ∀ w, qK (b⁻¹ * c.val.val w * w • b) = 1 := by
      intro w
      have h1 := ha (W.proj w)
      change (1 : Q.affinePoints (CommAlgCat.of F K)) =
        (qK b)⁻¹ * qK (c.val.val (Function.surjInv W.surjective_proj (W.proj w))) *
          W.proj w • qK b at h1
      rw [map_mul, map_mul, map_inv, W.smul_def, affinePointsTarget_smul,
        quotient_cocycle_congr W qK hq c (hs (W.proj w)).symm]
      exact h1.symm
    have hmem : ∀ w, ∃ y, zK y = b⁻¹ * c.val.val w * w • b :=
      fun w => (hker _).mp (hq1 w)
    choose d hd using hmem
    have hcoc : ∀ v w, d (v * w) = d v * v • d w := by
      intro v w
      apply hinj
      rw [map_mul, W.smul_def v (d w), affinePointsTarget_smul, hd, hd, hd, c.val.property]
      simp only [W.smul_def, map_mul, mul_smul, smul_mul', smul_inv']
      group
    let d' : Cocycle W.carrier (Z.affinePoints (CommAlgCat.of F K)) := ⟨d, hcoc⟩
    -- `d` is locally constant because `zK ∘ d` is and `zK` is injective
    have hlc : IsLocallyConstant d := by
      refine IsLocallyConstant.desc d zK ?_ hinj
      have : (zK ∘ d) = fun w => b⁻¹ * c.val.val w * W.proj w • b := funext hd
      rw [this]
      exact ((IsLocallyConstant.const b⁻¹).mul c.property.1).mul
        ((smul_isLocallyConstant G b).comp_continuous W.continuous_proj)
    obtain ⟨-, φ, ⟨i, ψ, hψ⟩, hZφ, hφ⟩ := c.property
    -- `ψ` takes values in `Z(K)` on all of `u_{E/F,n}(K)`, since `levelProj i` is surjective
    have hψmem : ∀ y, ψ y ∈ pointSubgroup K z := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj i y
      have := hZφ x
      rw [hψ] at this
      exact this
    let ψ' : LevelU i →* Z.affinePoints (CommAlgCat.of F K) :=
      (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (ψ.codRestrict _ hψmem)
    have hzψ : ∀ y, zK (ψ' y) = ψ y := fun y =>
      MonoidHom.apply_ofInjective_symm hinj _
    have hrig : IsRigidCocycle W (Z.affinePoints (CommAlgCat.of F K)) (pointSubgroup K (𝟙 Z))
        d' := by
      refine ⟨hlc, ψ'.comp (levelProj i), ⟨i, ψ', rfl⟩, fun x => ⟨ψ' (levelProj i x), by simp⟩,
        fun x => ?_⟩
      apply hinj
      change zK (d (W.incl x)) = zK (ψ' (levelProj i x))
      rw [hd, hzψ, show ψ (levelProj i x) = φ x by rw [hψ]; rfl, ← hφ x, W.smul_def,
        W.proj_incl, one_smul]
      have hcen := Subgroup.mem_center_iff.mp
        (pointSubgroup_le_center hz
          (show c.val.val (W.incl x) ∈ pointSubgroup K z by rw [hφ]; exact hZφ x)) b
      rw [mul_assoc, ← hcen, inv_mul_cancel_left]
    refine ⟨Quotient.mk _ ⟨d', hrig⟩, Quotient.sound ⟨b⁻¹, fun w => ?_⟩⟩
    change c.val.val w = b⁻¹⁻¹ * zK (d w) * w • b⁻¹
    rw [hd, smul_inv', inv_inv]
    group
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | h c =>
    refine Quotient.sound ⟨1, fun σ => ?_⟩
    change (1 : Q.affinePoints (CommAlgCat.of F K)) =
      1⁻¹ * qK (zK (c.val.val (Function.surjInv W.surjective_proj σ))) * σ • 1
    rw [inv_one, one_mul, smul_one, mul_one, hq _ ⟨_, rfl⟩]

end Fibre

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local in
/-- A field carrying a local invariant in the sense of `IsLocalInvariant` has characteristic
`0`: a nonarchimedean local field by the hypothesis of that case, `ℝ` and `ℂ` because they
have characteristic `0`. -/
theorem charZero_of_isLocalInvariant [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (h : IsLocalInvariant F K inv) : CharZero F := by
  cases h with
  | nonarchimedean v t hF h0 => exact h0
  | archimedean hF =>
    rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
    · exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local in
/-- The second conjunct of `QuotientMapStatement`: for `K` a separable closure of a field `F`
with a local invariant, `fibre_neutral` with the surjectivity of the projections
`u(K) → u_{E/F,n}(K)` supplied by `LevelProjSurjectiveStatement`. -/
theorem fibre_of_levelProjSurjective (hL : LevelProjSurjectiveStatement.{u}) [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) {G Z Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G) [Mono z.hom.hom] (hz : IsCentral z)
    (q : G ⟶ Q) (hqs : Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)))
    (hker : ∀ g : G.affinePoints (CommAlgCat.of F K),
      G.affinePointsTarget q (CommAlgCat.of F K) g = 1 ↔ g ∈ pointSubgroup K z)
    (x : SchemeRigidH1 W z) :
    schemeToQuotient W z q (fun x => (hker _).mpr ⟨x, rfl⟩) x = neutral _ _ ↔
      x ∈ Set.range (schemeMap W (𝟙 Z) z z (𝟙 Z) (by simp)) :=
  haveI := charZero_of_isLocalInvariant hinv
  fibre_neutral W z hz q hqs hker (hL F K) x

end Langlands.Endoscopy.Rigid.QuotientMap
