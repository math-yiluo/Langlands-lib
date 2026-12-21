import Langlands.Endoscopy.Weighted.TameCocycle
import Langlands.Endoscopy.Weighted.TameCocycleValue

/-! # Proof of the tame matching of torus cocycle representatives -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open Langlands.Ngo.Counting ValuativeRel LocalGalois LocalGalois.Separable Henniart.Laumon
open LocalDuality Representation TwistedConjugacy
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

section Frame

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "O" => fixedFieldIntegers F

/-- For every `n`-th root of unity `ζ` of `k̄` there is an automorphism of the separable closure
fixing the `n`-th roots of unity whose root ratio at `n` has residue `ζ`. -/
theorem TameFrame.exists_kummerFamily (B : TameFrame A) (n : TameIndex (ringChar k)) :
    ∃ h : rootsOfUnity n.val (AlgebraicClosure k) → Gal(Ω/F),
      (∀ ζ, ∀ w : Ω, w ^ n.val = 1 → h ζ w = w) ∧
      ∀ ζ, B.residue (IsLocalRing.residue O (B.galRootRatio (h ζ) n)) =
        ((ζ : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) := by
  refine ⟨fun ζ => ((B.kummerInertiaEquiv n).symm ζ).val.liftNormal Ω,
    fun ζ w hw => ?_, fun ζ => ?_⟩
  · set r := (B.kummerInertiaEquiv n).symm ζ
    have hwE : w ∈ B.kummerField n := B.mem_kummerField_of_pow_eq_one n hw
    have h1 := B.liftNormal_kummer n r.val ⟨w, hwE⟩
    have h2 : r.val ⟨w, hwE⟩ = ⟨w, hwE⟩ :=
      r.prop ⟨w, hwE⟩ (Subtype.ext (by simpa using hw))
    change r.val.liftNormal Ω w = w
    rw [show w = ((⟨w, hwE⟩ : B.kummerField n) : Ω) from rfl, h1, h2]
  · rw [← B.kummerRoot_restrictNormal n, AlgEquiv.restrict_liftNormal,
      ← B.kummerInertiaEquiv_apply, Equiv.apply_symm_apply]

/-- The value of a character at a cocycle built from the Kummer point is a graded monomial:
if `z` is trivial on inertia with `z(Fr) = a`, `N_f(a) = 1`, `f ∣ M`, and `g` acts on the
`(q ^ M - 1)`-th roots of unity of `k̄` as `x ↦ x ^ {q ^ c}`, then `χ(z(g))` lies in the piece of
index `S / n` of the tame field with reduction `W`, where `S` and `W` are as in
`TameFrame.exists_piece_frobeniusNorm`. -/
theorem TameFrame.exists_piece_cocycle (B : TameFrame A) (G : TameGrading B)
    (n : TameIndex (ringChar k)) [Fintype Gal(B.kummerField n/F)]
    [Fintype (rootsOfUnity n.val (AlgebraicClosure k))]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ (open scoped Classical in Finset.univ.filter (· ∈ B.kummerInertia n)),
        B.kummerFactor n T x χ r)
    {Fr : Gal(Ω/F)} (hFrL : IsFrobeniusLift (separableInertia F) Fr)
    (hFr : ∀ e, Fr (B.root e) = B.root e)
    (hFres : B.residueAut Fr = Galois.FiniteField.arithmetic k (AlgebraicClosure k))
    (z : Cocycle Gal(Ω/F) (affinePoints T.toGrp (CommAlgCat.of F Ω)))
    (hz : IsLocallyConstant z.val) (hzi : ∀ i : separableInertia F, z.val i.val = 1)
    (hzFr : z.val Fr = a) {f M : ℕ}
    (hnorm : frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a f = 1)
    (hM : 0 < M) (hfM : f ∣ M)
    (h : rootsOfUnity n.val (AlgebraicClosure k) → Gal(Ω/F))
    (hfix : ∀ ζ, ∀ w : Ω, w ^ n.val = 1 → h ζ w = w)
    (hres : ∀ ζ, B.residue (IsLocalRing.residue O (B.galRootRatio (h ζ) n)) =
      ((ζ : (AlgebraicClosure k)ˣ) : AlgebraicClosure k))
    (g : Gal(Ω/F)) {c : ℕ}
    (hc : ∀ x : AlgebraicClosure k, x ^ (Nat.card k ^ M - 1) = 1 →
      B.residueAut g x = x ^ (Nat.card k ^ c))
    (χ : geometricCharacters T)
    (E : ℕ → rootsOfUnity n.val (AlgebraicClosure k) → ℤ)
    (hEx : ∀ j ζ, E j ζ = latticePairing _
      (characterLattice.galoisRepresentation F Ω T (Fr ^ j * h ζ)⁻¹ χ)
      (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x)) :
    ∃ (y : B.tameField)
      (hy : y ∈ G.graded.piece ((((Finset.range c ×ˢ Finset.univ).sum
        fun p => E p.1 p.2 : ℤ) : ℚ) / (n.val : ℚ))),
      y.val = (geometricValue χ (z.val g) : Ω) ∧
      G.graded.reduce _ ⟨y, hy⟩ = (Finset.range c ×ˢ Finset.univ).prod fun p =>
        ((((p.2 : rootsOfUnity n.val (AlgebraicClosure k)) : (AlgebraicClosure k)ˣ) :
          AlgebraicClosure k) ^ (Nat.card k ^ p.1)) ^ E p.1 p.2 := by
  have hper : frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) (z.val Fr) M = 1 := by
    rw [hzFr]
    exact (frobeniusNorm_eq_of_modEq _ a hnorm (Nat.modEq_zero_iff_dvd.mpr hfM)).trans rfl
  rw [B.cocycle_eq_frobeniusNorm hFrL hFres z hz hzi hM hper g hc, hzFr]
  exact B.exists_piece_frobeniusNorm G n T hE x a ha hFr hFres h hfix hres c χ E hEx

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Two classes with the same image under an isomorphism to the torsion coinvariants are
equal. -/
theorem lcClass_eq_of_val {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (d : TorusH1 F Ω T ≃* TorusClasses F Ω T)
    {z : Cocycle Gal(Ω/F) (affinePoints T.toGrp (CommAlgCat.of F Ω))}
    {hz : IsLocallyConstant z.val} {c : TorusH1 F Ω T}
    {w : Coinvariants (torusAction F Ω T)} (hzw : (d (lcClass z hz)).toAdd.val = w)
    (hc : (d c).toAdd.val = w) : lcClass z hz = c :=
  d.injective (Multiplicative.toAdd.injective (Subtype.ext (hzw.trans hc.symm)))

end Frame

section Chart

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of L))}

/-- An automorphism `h` of the first separable closure fixing the `n`-th roots of unity has a
partner `h'` on the second side: it acts in the same way on the characters, fixes the `n`-th
roots of unity, and has root ratios with the same residues. -/
theorem LabelledChart.exists_partner (A : LabelledChart P ρ S l T) (B : LabelledChart Q ρ S l U)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    {n : TameIndex (ringChar k)} (h : Gal(SeparableClosure F/F))
    (hfix : ∀ w : SeparableClosure F, w ^ n.val = 1 → h w = w) :
    ∃ h' : Gal(SeparableClosure L/L),
      latticeAction A.characters h = latticeAction B.characters h' ∧
      (∀ w : SeparableClosure L, w ^ n.val = 1 → h' w = w) ∧
      ∀ e, Q.tame.residue (IsLocalRing.residue _ (Q.tame.galRootRatio h' e)) =
        P.tame.residue (IsLocalRing.residue _ (P.tame.galRootRatio h e)) := by
  have := P.tame.normal_tameField
  have := Q.tame.normal_tameField
  obtain ⟨τ, hτ, -⟩ := P.tame.existsUnique_operator (h.restrictNormal P.tame.tameField)
  obtain ⟨σ', hσ'⟩ := Q.tame.exists_realizes τ
  have hP := (P.tame.realizes_iff τ _ h
    (fun a => AlgEquiv.restrictNormal_apply P.tame.tameField h a)).mp hτ
  have hQ := (Q.tame.realizes_iff τ σ' (σ'.liftNormal (SeparableClosure L))
    (fun b => (AlgEquiv.liftNormal_commutes σ' (SeparableClosure L) b).symm)).mp hσ'
  refine ⟨σ'.liftNormal (SeparableClosure L), ?_, fun w hw => ?_,
    fun e => (hQ.2 e).trans (hP.2 e).symm⟩
  · exact A.latticeAction_eq_of_realizes B hp hτ
      (fun a => (AlgEquiv.restrictNormal_apply P.tame.tameField h a).symm) hσ'
      (fun b => AlgEquiv.liftNormal_commutes σ' (SeparableClosure L) b)
  · have hk : ∀ x : AlgebraicClosure k, x ^ n.val = 1 →
        Q.tame.residueAut (σ'.liftNormal (SeparableClosure L)) x = Q.tame.residueAut 1 x := by
      intro x hx
      rw [hQ.1, ← hP.1, map_one,
        P.tame.residueAut_eq_of_roots (g := 1) (fun w hw => hfix w hw) hx, map_one]
    exact Q.tame.apply_eq_of_residueAut hk hw

end Chart

set_option maxHeartbeats 1000000 in
/-- Two labelled charts over the same list, cup-normalized classes whose images are the
projections of one cocharacter, and locally constant representatives trivial off the tame
fields whose values at automorphisms realizing a common tame operator have the same graded
terms. -/
theorem tameCocycleMatching : TameCocycleMatchingStatement := by
  intro D Γ _ _ k _ _ F _ _ _ _ L _ _ _ _ π₀ π π' P Q ρ S l T U A B N hgood hr hT hU y dA dB
    hdA hdB c c' hc hc'
  classical
  have hp := WaldspurgerGood.weyl_unit (k := k) hgood hr ρ
  obtain ⟨n, hE, hE'⟩ := A.exists_common_kummerField_splitting B hT hU hp
  let _ : Fintype Gal(P.tame.kummerField n/F) := Fintype.ofFinite _
  let _ : Fintype Gal(Q.tame.kummerField n/L) := Fintype.ofFinite _
  have : NeZero n.val := ⟨n.prop.1.ne'⟩
  let _ : Fintype (rootsOfUnity n.val (AlgebraicClosure k)) := Fintype.ofFinite _
  obtain ⟨Fr, hFrabs, hFrres, hFrroot⟩ := P.tame.exists_frobenius
  obtain ⟨Fr', hFrabs', hFrres', hFrroot'⟩ := Q.tame.exists_frobenius
  have hFrL := isFrobeniusLift_of_arithmetic F Fr hFrabs
  have hFrL' := isFrobeniusLift_of_arithmetic L Fr' hFrabs'
  obtain ⟨x, hx⟩ := (cocharacterLattice.towerExtension_bijective F (P.tame.kummerField n)
    (SeparableClosure F) T hE).2 (A.cocharacters y)
  obtain ⟨x', hx'⟩ := (cocharacterLattice.towerExtension_bijective L (Q.tame.kummerField n)
    (SeparableClosure L) U hE').2 (B.cocharacters y)
  have htor : Coinvariants.mk (torusAction F (SeparableClosure F) T)
      (cocharacterLattice.towerExtension F (P.tame.kummerField n) (SeparableClosure F) T x) ∈
      Submodule.torsion ℤ (Coinvariants (torusAction F (SeparableClosure F) T)) := by
    rw [hx]
    have := (dA c).toAdd.prop
    rw [hc] at this
    exact this
  have htor' : Coinvariants.mk (torusAction L (SeparableClosure L) U)
      (cocharacterLattice.towerExtension L (Q.tame.kummerField n) (SeparableClosure L) U x') ∈
      Submodule.torsion ℤ (Coinvariants (torusAction L (SeparableClosure L) U)) := by
    rw [hx']
    have := (dB c').toAdd.prop
    rw [hc'] at this
    exact this
  obtain ⟨a, z, hz, ha, hzi, hzFr, hnorm, hcl⟩ :=
    P.tame.exists_tameCocycle n T hT hE x htor hFrabs (hFrroot n)
  obtain ⟨a', z', hz', ha', hzi', hzFr', hnorm', hcl'⟩ :=
    Q.tame.exists_tameCocycle n U hU hE' x' htor' hFrabs' (hFrroot' n)
  refine ⟨z, hz, z', hz', ?_, ?_, fun g hg => hzi ⟨g, P.tame.mem_separableInertia_of_fixes hg⟩,
    fun g hg => hzi' ⟨g, Q.tame.mem_separableInertia_of_fixes hg⟩, ?_⟩
  · exact lcClass_eq_of_val dA ((hcl dA hdA).trans
      (congrArg (Coinvariants.mk (torusAction F (SeparableClosure F) T)) hx)) hc
  · exact lcClass_eq_of_val dB ((hcl' dB hdB).trans
      (congrArg (Coinvariants.mk (torusAction L (SeparableClosure L) U)) hx')) hc'
  intro τ g g' σ σ' hσ hgσ hσ' hgσ' χ
  have hP := (P.tame.realizes_iff τ σ g (fun a => (hgσ a).symm)).mp hσ
  have hQ := (Q.tame.realizes_iff τ σ' g' (fun b => (hgσ' b).symm)).mp hσ'
  have hf : 0 < orderOf (Fr.restrictNormal (P.tame.kummerField n)) * n.val :=
    Nat.mul_pos (orderOf_pos _) n.prop.1
  have hf' : 0 < orderOf (Fr'.restrictNormal (Q.tame.kummerField n)) * n.val :=
    Nat.mul_pos (orderOf_pos _) n.prop.1
  have hM := Nat.mul_pos hf hf'
  obtain ⟨m, hm⟩ := P.tame.exists_frobenius_exponent hFrL hFrres hM g
  have hm' : ∀ w : AlgebraicClosure k, w ^ (Nat.card k ^ (
      (orderOf (Fr.restrictNormal (P.tame.kummerField n)) * n.val) *
      (orderOf (Fr'.restrictNormal (Q.tame.kummerField n)) * n.val)) - 1) = 1 →
      Q.tame.residueAut g' w = w ^ (Nat.card k ^ m) := by
    intro w hw
    rw [hQ.1, ← hP.1]
    exact hm w hw
  obtain ⟨h, hfix, hres⟩ := P.tame.exists_kummerFamily n
  choose h' hh' hfix' hres' using fun ζ => A.exists_partner B hp (n := n) (h ζ) (hfix ζ)
  have hres'' : ∀ ζ, Q.tame.residue (IsLocalRing.residue _ (Q.tame.galRootRatio (h' ζ) n)) =
      ((ζ : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) := fun ζ =>
    (hres' ζ n).trans (hres ζ)
  have hFrFr' : latticeAction A.characters Fr = latticeAction B.characters Fr' := by
    refine A.latticeAction_eq_of_residue B hp (hFrres.trans hFrres'.symm) fun e => ?_
    rw [P.tame.galRootRatio_eq_of_apply_root Fr e (u := 1) (by rw [hFrroot e]; simp),
      Q.tame.galRootRatio_eq_of_apply_root Fr' e (u := 1) (by rw [hFrroot' e]; simp)]
    simp only [map_one]
  let E : ℕ → rootsOfUnity n.val (AlgebraicClosure k) → ℤ := fun j ζ =>
    D.datum.toLinearMap (latticeAction A.characters (Fr ^ j * h ζ)⁻¹ χ) y
  have hEx : ∀ j ζ, E j ζ = latticePairing _
      (characterLattice.galoisRepresentation F (SeparableClosure F) T (Fr ^ j * h ζ)⁻¹
        (A.characters χ))
      (cocharacterLattice.towerExtension F (P.tame.kummerField n) (SeparableClosure F) T x) := by
    intro j ζ
    rw [hx, A.pairing_galoisRepresentation]
  have hEx' : ∀ j ζ, E j ζ = latticePairing _
      (characterLattice.galoisRepresentation L (SeparableClosure L) U (Fr' ^ j * h' ζ)⁻¹
        (B.characters χ))
      (cocharacterLattice.towerExtension L (Q.tame.kummerField n) (SeparableClosure L) U x') := by
    intro j ζ
    rw [hx', B.pairing_galoisRepresentation, ← latticeAction_inv_eq _ _
      (latticeAction_mul_eq _ _ (latticeAction_pow_eq _ _ hFrFr' j) (hh' ζ))]
  obtain ⟨u, hu, hvu, hru⟩ := P.tame.exists_piece_cocycle P.grading n T hE x a ha hFrL hFrroot
    hFrres z hz hzi hzFr hnorm hM (dvd_mul_right _ _) h hfix hres g hm (A.characters χ) E hEx
  obtain ⟨v, hv, hvv, hrv⟩ := Q.tame.exists_piece_cocycle Q.grading n U hE' x' a' ha' hFrL'
    hFrroot' hFrres' z' hz' hzi' hzFr' hnorm' hM (dvd_mul_left _ _) h' hfix' hres'' g' hm'
    (B.characters χ) E hEx'
  refine ⟨u, v, hvu, hvv, SameGradedTerm.of_nonzero ?_ hru hrv⟩
  exact Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ (pow_ne_zero _ (Units.ne_zero _))

end Langlands.Endoscopy.Weighted
