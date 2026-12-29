import Batteries.Tactic.OpenPrivate
import Langlands.Stabilization.Local.TwistedEquisingular
import Langlands.Stabilization.Local.GeometricWeightsProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass

/-! # Factorization of the regular centralizer and support of evaluations -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private regular_of_geometric from Langlands.Stabilization.Local.GeometricWeightsProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

omit [CharZero F] in
/-- Use the defining cocharacter of the parabolic on arbitrary test schemes. -/
private theorem factor (L : SourceLevi X M) (p : L.L.regular)
    (R : RegularModel X.α (L.L.ambient p).val) :
    ∃ k : R.Z ⟶ M.G, k ≫ L.L.levi ≫ L.L.incl = R.i := by
  obtain ⟨ψ, hc, he, hp⟩ := L.L.exists_invariantCocharacter
  have hψ : ψ ≫ (adjointAt M.α p.val.val).hom = ψ := by
    rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
  have hfix : (ψ ≫ L.L.levi ≫ L.L.incl) ≫ (adjointAt X.α (L.L.chart.j p.val.val)).hom =
      ψ ≫ L.L.levi ≫ L.L.incl := by
    rw [Category.assoc, ← L.L.leviSquare p.val.val, ← Category.assoc, hψ]
  have hle : SubgroupFunctor.range (ψ ≫ L.L.levi ≫ L.L.incl) ≤
      endomorphismFixedSubgroup (adjointAt X.α (L.L.ambient p).val).hom :=
    (range_le_endomorphismFixedSubgroup_iff _ _).mpr hfix
  let u := R.represents.liftOfLE _ hle
  have hu : u ≫ R.i = ψ ≫ L.L.levi ≫ L.L.incl := R.represents.liftOfLE_comp _ hle
  have hin : SubgroupFunctor.range R.i ≤ Dynamic.centralizer (ψ ≫ L.L.levi ≫ L.L.incl) := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← hu]
    intro T x hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    intro V b t
    let _ : IsCommMonObj R.Z.X := R.commutative
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ u.hom.hom) ≫ R.i.hom.hom) =
      ((t ≫ u.hom.hom) ≫ R.i.hom.hom) * ((b ≫ a) ≫ R.i.hom.hom)
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  have rep := L.L.leviRepresents ψ hp
  exact ⟨rep.liftOfLE _ hin, rep.liftOfLE_comp _ hin⟩

private theorem regular_conj (M : SourceSpace F) (p : Regular M.α) (g : rationalPoints M.G) :
    Nonempty (RegularModel M.α ((rationalTwist M.α).conj g p.val)) := by
  have self : geometricConjugate M.α p.val p.val := ⟨1, twistedSpace_conj_one _ _⟩
  exact regular_of_geometric M.D.reductive p.property.some (geometricConjugate_conj self g)

private theorem orbit_class (L : SourceLevi X M) (p : L.L.regular) :
    EquisingularClass L false {x | (rationalTwist M.α).IsConjugate ⊤ p.val.val x} := by
  refine ⟨⟨p.val.val, ⟨1, Subgroup.mem_top _, twistedSpace_conj_one _ _⟩, fun _ => Iff.rfl⟩, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  let q : Regular M.α := ⟨_, regular_conj M p.val g⟩
  have hq : q ∈ L.L.regular := by
    change Nonempty (RegularModel X.α (L.L.chart.j ((rationalTwist M.α).conj g p.val.val)))
    rw [L.L.j_conj]
    exact regular_conj X (L.L.ambient p) (L.L.chart.i g)
  let r : L.L.regular := ⟨q, hq⟩
  obtain ⟨R⟩ := (L.L.ambient r).property
  obtain ⟨k, hk⟩ := factor L r R
  refine ⟨q.property.some.semisimple, R.toSemisimpleModel, identityComponentι R.Z ≫ k, ?_⟩
  rw [Category.assoc, hk]

private theorem orbit_support (L : SourceLevi X M) (p : L.L.regular) :
    M.tests.eval p.val ∈ sourceOver M {x | (rationalTwist M.α).IsConjugate ⊤ p.val.val x} := by
  have src := (sourceStabilityLaws M X).1 L
  refine ⟨src.1 (src.2 p), ?_⟩
  intro f hf
  have vanish (g : rationalPoints M.G) : f.val ((rationalTwist M.α).conj g p.val.val) = 0 := by
    have hs := (regular_conj M p.val g).some.semisimple
    refine hf _ ⟨_, ⟨g, Subgroup.mem_top _, rfl⟩, hs, 1, Subgroup.one_mem _, ?_,
      (rationalTwist M.α).one_left _⟩
    intro n ρ
    simp
  have hz : weightedOrbit (rationalTwist M.α) p.val.val (M.D.le p.val) M.D.ω f.val = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [descend_mk, vanish, mul_zero, Pi.zero_apply]
    · rfl
  change sqrtDiscriminant M.α p.val.val * orbital (rationalTwist M.α) p.val.val (M.D.le p.val)
    (M.D.neutral p.val) M.D.ω f.val = 0
  simp [orbital, hz]

theorem twistedEquisingular : TwistedEquisingularStatement := by
  intro F _ _ _ _ _ X M L
  refine ⟨factor L, fun p => ⟨orbit_class L p, orbit_support L p⟩, ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, rfl⟩
  let r : L.L.regular := ⟨p, hp⟩
  have inc : sourceOver M {x | (rationalTwist M.α).IsConjugate ⊤ r.val.val x} ≤
      equisingularSupport L := le_iSup₂_of_le _ (orbit_class L r) le_rfl
  exact inc (orbit_support L r)

end Langlands.Stabilization.Local.Twisted
