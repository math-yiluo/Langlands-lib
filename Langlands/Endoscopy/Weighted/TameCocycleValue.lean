import Langlands.Endoscopy.Weighted.TameCoordinates

/-! # Character values of Frobenius norms of the Kummer point as graded monomials -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open ValuativeRel LocalGalois.Separable Henniart.Laumon LocalDuality Representation
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- An automorphism fixing the `n`-th roots of unity, with residue of the root ratio at `n`
equal to `ζ`, restricts on the Kummer field to the element of `Gal(E_n/F(μ_n))` attached to
`ζ`. -/
theorem TameFrame.restrictNormal_mem_kummerInertia_of_fixes (B : TameFrame A)
    (n : TameIndex (ringChar k)) {h : Gal(Ω/F)} (hfix : ∀ ζ : Ω, ζ ^ n.val = 1 → h ζ = ζ) :
    h.restrictNormal (B.kummerField n) ∈ B.kummerInertia n := by
  intro ζ hζ
  apply Subtype.ext
  rw [B.restrictNormal_kummer n]
  apply hfix
  rw [← IntermediateField.coe_pow, hζ, IntermediateField.coe_one]

theorem TameFrame.kummerRoot_restrictNormal (B : TameFrame A) (n : TameIndex (ringChar k))
    (h : Gal(Ω/F)) :
    ((B.kummerRoot n (h.restrictNormal (B.kummerField n)) : (AlgebraicClosure k)ˣ) :
      AlgebraicClosure k) =
      B.residue (IsLocalRing.residue O (B.galRootRatio h n)) := by
  rw [B.coe_kummerRoot, TameFrame.kummerResidue]
  congr 2
  apply B.galRootRatio_liftNormal_kummer
  rw [B.restrictNormal_kummer n, B.apply_root_eq_mul h n]

/-- The value of `χ` at the Frobenius norm `N_c(a)` of the Kummer point, indexed by the
`n`-th roots of unity of `k̄` through automorphisms `h ζ` with those residues. -/
theorem TameFrame.geometricValue_frobeniusNorm_eq_prod (B : TameFrame A)
    (n : TameIndex (ringChar k)) [Fintype Gal(B.kummerField n/F)]
    [Fintype (rootsOfUnity n.val (AlgebraicClosure k))]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ (open scoped Classical in Finset.univ.filter (· ∈ B.kummerInertia n)),
        B.kummerFactor n T x χ r)
    (Fr : Gal(Ω/F)) (h : rootsOfUnity n.val (AlgebraicClosure k) → Gal(Ω/F))
    (hfix : ∀ ζ, ∀ w : Ω, w ^ n.val = 1 → h ζ w = w)
    (hres : ∀ ζ, B.residue (IsLocalRing.residue O (B.galRootRatio (h ζ) n)) =
      ((ζ : (AlgebraicClosure k)ˣ) : AlgebraicClosure k))
    (c : ℕ) (χ : geometricCharacters T) :
    (geometricValue χ (frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a c) : Ω) =
      ∏ j ∈ Finset.range c, ∏ ζ : rootsOfUnity n.val (AlgebraicClosure k),
        (Fr ^ j * h ζ) (B.root n) ^ latticePairing _
          (characterLattice.galoisRepresentation F Ω T (Fr ^ j * h ζ)⁻¹ χ)
          (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x) := by
  classical
  have hroot : ∀ ζ, B.kummerRoot n ((h ζ).restrictNormal (B.kummerField n)) = ζ := fun ζ =>
    Subtype.ext (Units.ext ((B.kummerRoot_restrictNormal n (h ζ)).trans (hres ζ)))
  rw [B.geometricValue_frobeniusNorm n T hE x a (by convert ha using 3) Fr c χ]
  refine Finset.prod_congr rfl fun j _ => ?_
  symm
  refine Finset.prod_nbij' (fun ζ => (h ζ).restrictNormal (B.kummerField n))
    (fun r => B.kummerRoot n r) (fun ζ _ => ?_) (fun r _ => Finset.mem_univ _)
    (fun ζ _ => hroot ζ) (fun r hr => ?_) (fun ζ _ => ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, B.restrictNormal_mem_kummerInertia_of_fixes n (hfix ζ)⟩
  · rw [Finset.mem_filter] at hr
    exact B.kummerRoot_injOn n (B.restrictNormal_mem_kummerInertia_of_fixes n (hfix _)) hr.2
      (hroot _)
  · have hmul : Fr.restrictNormal (B.kummerField n) ^ j * (h ζ).restrictNormal (B.kummerField n) =
        (Fr ^ j * h ζ).restrictNormal (B.kummerField n) := by
      change AlgEquiv.restrictNormalHom (B.kummerField n) Fr ^ j *
          AlgEquiv.restrictNormalHom (B.kummerField n) (h ζ) =
        AlgEquiv.restrictNormalHom (B.kummerField n) (Fr ^ j * h ζ)
      rw [map_mul, map_pow]
    rw [hmul, B.kummerFactor_restrictNormal n T hE x]

/-- The value of `χ` at `N_c(a)` is a graded monomial: it lies in the tame field, in the
piece of index `S / n`, with reduction `W`, where
`S = Σ_{j < c, ζ} E(j, ζ)`, `W = ∏_{j < c, ζ} (ζ ^ {q ^ j}) ^ {E(j, ζ)}` and
`E(j, ζ) = ⟨(Fr^j h ζ)⁻¹ χ, x⟩`. -/
theorem TameFrame.exists_piece_frobeniusNorm (B : TameFrame A) (G : TameGrading B)
    (n : TameIndex (ringChar k)) [Fintype Gal(B.kummerField n/F)]
    [Fintype (rootsOfUnity n.val (AlgebraicClosure k))]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ (open scoped Classical in Finset.univ.filter (· ∈ B.kummerInertia n)),
        B.kummerFactor n T x χ r)
    {Fr : Gal(Ω/F)} (hFr : ∀ e, Fr (B.root e) = B.root e)
    (hFres : B.residueAut Fr = Galois.FiniteField.arithmetic k (AlgebraicClosure k))
    (h : rootsOfUnity n.val (AlgebraicClosure k) → Gal(Ω/F))
    (hfix : ∀ ζ, ∀ w : Ω, w ^ n.val = 1 → h ζ w = w)
    (hres : ∀ ζ, B.residue (IsLocalRing.residue O (B.galRootRatio (h ζ) n)) =
      ((ζ : (AlgebraicClosure k)ˣ) : AlgebraicClosure k))
    (c : ℕ) (χ : geometricCharacters T)
    (E : ℕ → rootsOfUnity n.val (AlgebraicClosure k) → ℤ)
    (hEx : ∀ j ζ, E j ζ = latticePairing _
      (characterLattice.galoisRepresentation F Ω T (Fr ^ j * h ζ)⁻¹ χ)
      (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x)) :
    ∃ (y : B.tameField)
      (hy : y ∈ G.graded.piece ((((Finset.range c ×ˢ Finset.univ).sum
        fun p => E p.1 p.2 : ℤ) : ℚ) / (n.val : ℚ))),
      y.val = (geometricValue χ (frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a c) : Ω) ∧
      G.graded.reduce _ ⟨y, hy⟩ = (Finset.range c ×ˢ Finset.univ).prod fun p =>
        ((((p.2 : rootsOfUnity n.val (AlgebraicClosure k)) : (AlgebraicClosure k)ˣ) :
          AlgebraicClosure k) ^ (Nat.card k ^ p.1)) ^ E p.1 p.2 := by
  set s := Finset.range c ×ˢ (Finset.univ : Finset (rootsOfUnity n.val (AlgebraicClosure k)))
  let u : ℕ × rootsOfUnity n.val (AlgebraicClosure k) → O :=
    fun p => B.galRootRatio (Fr ^ p.1 * h p.2) n
  have hu : ∀ p, u p ^ n.val = 1 := fun p => B.galRootRatio_pow _ n
  have hures : ∀ p, B.residue (IsLocalRing.residue O (u p)) =
      (((p.2 : (AlgebraicClosure k)ˣ) : AlgebraicClosure k)) ^ (Nat.card k ^ p.1) := by
    intro p
    change B.residue (IsLocalRing.residue O (B.galRootRatio (Fr ^ p.1 * h p.2) n)) = _
    rw [B.residue_galRootRatio_mul_of_fixes (B.pow_apply_root hFr p.1), hres, map_pow, hFres,
      arithmetic_pow_apply]
  have hval : (geometricValue χ (frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a c) : Ω) =
      ∏ p ∈ s, (((u p : U) : Ω) * B.root n) ^ E p.1 p.2 := by
    rw [B.geometricValue_frobeniusNorm_eq_prod n T hE x a ha Fr h hfix hres c χ,
      Finset.prod_product]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun ζ _ => ?_
    rw [hEx, B.apply_root_eq_mul]
  have hr := TameIndex.not_dvd_den_div n (∑ p ∈ s, E p.1 p.2)
  obtain ⟨y, hy1, hy2⟩ := G.lift_mem _ hr (∏ p ∈ s, B.residue (IsLocalRing.residue O (u p)) ^
    E p.1 p.2)
  refine ⟨y.val, y.prop, ?_, ?_⟩
  · rw [hval, B.prod_mul_root_zpow G n s u hu, hy1]
    rfl
  · rw [hy2]
    exact Finset.prod_congr rfl fun p _ => by rw [hures]

end Langlands.Endoscopy.Weighted
