import Langlands.AbelianVariety.FiniteField.TateQuotientDegree
import Langlands.AbelianScheme.AmpleSectionIsogenyDegree
import Langlands.AlgebraicGeometry.Picard.AlgClosedFieldAmpleMumfordEulerSquareProof

/-! # Polarization degree on a half-rank Tate quotient -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
  Langlands.AlgebraicGeometry.Modules.DerivedSections
  Rosati.MumfordTraceReduction

private abbrev sectionRank {K : Type u} [Field K]
    (A : AbelianScheme (Spec (.of K))) (L : LineBundle A.X.left) : ℕ :=
  Module.finrank K ((relativeGlobalSections A.X.hom).obj L.obj)

private theorem hasDegreeSquare_mumford_algClosed {K : Type u} [Field K] [IsAlgClosed K]
    (P : Prerequisites.{u}) {A : AbelianScheme (Spec (.of K))}
    (W : DualWitness A) (L : LineBundle A.X.left) (hL : L.IsAmple) :
    HasDegreeSquare (lineBundleMumford P A W L) (sectionRank A L) := by
  intro y
  let B := (LineBundle.pullback (unitSection A)).obj L
  let M := (RigidifiedLineBundle.forget _).obj (normalizedBundle P A L)
  let h := lineBundle_hasFiniteCohomology A L
  have hisog := (lineBundleMumford_isPolarization_overField P W L hL).1
  have hdeg := algClosedFieldAmpleMumfordEulerSquare P.preservation P.square K
    A W.hasDual L hL h B.inverse B.tensorInverseIso M.inverse M.tensorInverseIso
    (W.parameterMap P (lineBundleMumford P A W L)) rfl hisog.1 hisog.2.1 y
  rw [eulerCharacteristic_eq_finrank_ample A L hL h] at hdeg
  exact_mod_cast hdeg.symm

section Field

variable {k : Type u} [Field k] {A B : AbelianScheme (Spec (.of k))}

local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)

/-- The dimension of the space of sections of a line bundle after extension
to the algebraic closure. -/
def fieldMumfordDegreeIndex (A : AbelianScheme (Spec (.of k)))
    (L : LineBundle A.X.left) : ℕ :=
  sectionRank ((baseChange sₖ).obj A) ((LineBundle.pullback (pullback.fst A.X.hom sₖ)).obj L)

private theorem finrank_baseChange_isogeny (f : A ⟶ B) (hf : IsIsogeny f)
    (z : ((baseChange sₖ).obj B).X.left) (y : B.X.left) :
    (hom ((baseChange sₖ).map f)).finrank z = (hom f).finrank y := by
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (hom_baseChange_isPullback sₖ f) z).trans
    (finrank_eq_of_isIsogeny f hf _ y)

/-- The geometric section count of an ample line bundle is positive. -/
theorem fieldMumfordDegreeIndex_pos (L : LineBundle A.X.left) (hL : L.IsAmple) :
    0 < fieldMumfordDegreeIndex A L := by
  let A' := (baseChange sₖ).obj A
  let L' := (LineBundle.pullback (pullback.fst A.X.hom sₖ)).obj L
  have hL' := geometricallyAmpleBundle_of_field A L hL (AlgebraicClosure k) sₖ
  let h := lineBundle_hasFiniteCohomology A' L'
  have hn := eulerCharacteristic_ne_zero_of_isAmple A' L' hL' h
  rw [eulerCharacteristic_eq_finrank_ample A' L' hL' h] at hn
  exact Nat.pos_of_ne_zero (fun hz => hn (Int.natCast_eq_zero.mpr hz))

/-- The degree of the Mumford map of an ample bundle is the square of
its geometric section count. -/
theorem hasDegreeSquare_lineBundleMumford (P : Prerequisites.{u})
    (W : DualWitness A) (L : LineBundle A.X.left) (hL : L.IsAmple) :
    HasDegreeSquare (lineBundleMumford P A W L) (fieldMumfordDegreeIndex A L) := by
  let V := W.pullback P sₖ
  let L' := (LineBundle.pullback (pullback.fst A.X.hom sₖ)).obj L
  let lam := lineBundleMumford P A W L
  let f := (baseChange sₖ).map lam
  let E := W.baseChangeIso P sₖ V
  have hL' := geometricallyAmpleBundle_of_field A L hL (AlgebraicClosure k) sₖ
  have h := hasDegreeSquare_mumford_algClosed P V L' hL'
  have hcomp : f ≫ E.hom = lineBundleMumford P ((baseChange sₖ).obj A) V L' :=
    lineBundleMumford_pullback P A W L sₖ V
  rw [← hcomp] at h
  let hisog := (lineBundleMumford_isPolarization_overField P W L hL).1
  let : IsFinite (hom f) := (hisog.baseChange sₖ).1
  let : Flat (hom f) := (hisog.baseChange sₖ).2.1
  have hf : HasConstantDegree (hom f) ((fieldMumfordDegreeIndex A L) ^ 2) :=
    (hasConstantDegree_post_iso_iff (hom f) (underlyingSchemeIso E) _).mp h
  intro y
  let z := unitSection ((baseChange sₖ).obj (W.dual P)) (IsLocalRing.closedPoint (AlgebraicClosure k))
  exact (finrank_baseChange_isogeny lam hisog z y).symm.trans (hf z)

/-- Pullback along an isogeny over a field multiplies the geometric section
count of an ample line bundle by the degree of the isogeny. -/
theorem fieldMumfordDegreeIndex_pullback (r : B ⟶ A) (hr : IsIsogeny r)
    (L : LineBundle A.X.left) (hL : L.IsAmple) (y : A.X.left) :
    fieldMumfordDegreeIndex B ((LineBundle.pullback (hom r)).obj L) =
      (hom r).finrank y * fieldMumfordDegreeIndex A L := by
  let A' := (baseChange sₖ).obj A
  let B' := (baseChange sₖ).obj B
  let r' := (baseChange sₖ).map r
  let a := pullback.fst A.X.hom sₖ
  let b := pullback.fst B.X.hom sₖ
  let L' := (LineBundle.pullback a).obj L
  let h' := hr.baseChange sₖ
  let : IsFinite (hom r') := h'.1
  let : Flat (hom r') := h'.2.1
  have hL' := geometricallyAmpleBundle_of_field A L hL (AlgebraicClosure k) sₖ
  let e : (LineBundle.pullback b).obj ((LineBundle.pullback (hom r)).obj L) ≅
      (LineBundle.pullback (hom r')).obj L' :=
    (LineBundle.pullbackComp b (hom r)).app L ≪≫
      eqToIso (congrArg (fun f => (LineBundle.pullback f).obj L)
        (hom_baseChange_isPullback sₖ r).w) ≪≫
      ((LineBundle.pullbackComp (hom r') a).app L).symm
  let z := unitSection A' (IsLocalRing.closedPoint (AlgebraicClosure k))
  have h := finrank_globalSections_pullback_of_finite_flat (groupHom r').hom.hom L' hL' z
  change _ = (hom r').finrank z * sectionRank A' L' at h
  rw [finrank_baseChange_isogeny r hr z y] at h
  exact (((relativeGlobalSections B'.X.hom).mapIso ((LineBundle.forget _).mapIso e)).toLinearEquiv.finrank_eq).trans h

end Field

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.PolarizedFiniteLevel
  AbelianScheme.Rosati.MumfordTraceReduction
open Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (.of k))}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tₖ" => Over.mk (Spec.algebraMap k (AlgebraicClosure k))

/-- The polarization on an isotropic quotient of half the Tate rank has the
same degree as the original ample Mumford homomorphism. -/
theorem TatePrimeQuotient.exists_polarization_same_degree (P : Prerequisites.{u})
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    (W : DualWitness A) (L : LineBundle A.X.left) (hL : L.IsAmple)
    {g : ℕ} (hg : A.HasRelativeDimension g) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) (n : ℕ)
    {M : Submodule ℤ_[ℓ] (Tate.PrimeAdic.Level A Tₖ ℓ n)}
    (Q : TatePrimeQuotient A ℓ n M) (WB : DualWitness Q.D.B)
    (hM : ∀ x ∈ M, ∀ y ∈ M, tateFiniteWeilForm P W
      (lineBundleMumford P A W L) (ℓ ^ n) x y = 0)
    (hcard : Nat.card M = (ℓ ^ n) ^ g) :
    ∃ mu : Q.D.B ⟶ WB.dual P, WB.IsPolarization P mu ∧
      HasDegreeSquare mu (fieldMumfordDegreeIndex A L) := by
  obtain ⟨mu, hmu, heq⟩ := Q.exists_polarization_of_isotropic P compatibility W L hL ℓ hℓ n WB hM
  let N := ℓ ^ n
  let d := fieldMumfordDegreeIndex A L
  let L' := (LineBundle.pullback (hom Q.reverse)).obj L
  have hN : 0 < N := pow_pos (Fact.out : ℓ.Prime).pos n
  have hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hNu : IsUnit (N : Γ(Sₖ, ⊤)) := by
    simpa only [N, Nat.cast_pow] using hℓu.pow n
  let hr := (Q.reverse_isogeny_etale ℓ hℓ n).1
  let : IsFinite (hom Q.reverse) := hr.1
  let : Flat (hom Q.reverse) := hr.2.1
  have hL' : L'.IsAmple := affinePullbackAmple (hom Q.reverse) L hL
  obtain ⟨g', hg'⟩ := Tate.exists_hasRelativeDimension Q.D.B
  have hgB : Q.D.B.HasRelativeDimension g :=
    (eq_dimension_of_finite_flat (groupHom Q.reverse).hom.hom hg' hg) ▸ hg'
  have hNisog : IsIsogeny (N • 𝟙 Q.D.B) := by
    change GroupScheme.IsIsogeny (groupHom (N • 𝟙 Q.D.B))
    rw [Tate.groupHom_nsmul_id]
    exact multiplication_isIsogeny_of_isUnit Q.D.B N hNu
  let z := unitSection A (IsLocalRing.closedPoint k)
  have hd : fieldMumfordDegreeIndex Q.D.B L' = N ^ g * d :=
    (fieldMumfordDegreeIndex_pullback Q.reverse hr L hL z).trans
      (congrArg (· * d) (Q.finrank_reverse_of_card hg hℓ hcard z))
  have hmul : N • mu = lineBundleMumford P Q.D.B WB L' :=
    heq.trans (lineBundleMumford_homPullback P W WB Q.reverse L).symm
  have hcomp : (N • 𝟙 Q.D.B) ≫ mu = N • mu := by
    rw [Preadditive.nsmul_comp, Category.id_comp]
  refine ⟨mu, hmu, fun y => ?_⟩
  have hdeg := finrank_comp_of_isIsogeny (N • 𝟙 Q.D.B) mu hNisog hmu.1
    (N ^ (2 * g)) (finrank_nsmul_id_of_isUnit hgB N hN hNu) y y
  rw [hcomp, hmul, hasDegreeSquare_lineBundleMumford P WB L' hL' y, hd,
    mul_pow, ← pow_mul, Nat.mul_comm g 2] at hdeg
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos hN _) hdeg).symm

end Langlands.AbelianVariety

#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.hasDegreeSquare_mumford_algClosed
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.finrank_baseChange_isogeny
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.fieldMumfordDegreeIndex
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.fieldMumfordDegreeIndex_pos
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.hasDegreeSquare_lineBundleMumford
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.fieldMumfordDegreeIndex_pullback
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.exists_polarization_same_degree
