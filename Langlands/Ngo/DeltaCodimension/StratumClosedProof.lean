import Langlands.Ngo.DeltaCodimension.StratumClosure
import Langlands.Ngo.DeltaCodimension.GeneratorExtensionProof
import Langlands.Ngo.DeltaCodimension.StratumDiscriminantProof
import Langlands.Ngo.DeltaCodimension.StratumIndexProof
import Langlands.Ngo.DeltaCodimension.StratumJetsProof
import Langlands.Ngo.DeltaCodimension.GeometricJetsProof
import Langlands.Ngo.DeltaCodimension.StratumSpecializationProof
import Langlands.Algebra.AffineJet.Truncation
import Langlands.AlgebraicGeometry.OrderLocusProof
import Langlands.AlgebraicGeometry.ValuativeClosedProof
import Langlands.Galois.Local.SpectralProof

/-! # Relative closedness of root valuation strata at fixed discriminant order -/

set_option autoImplicit false
noncomputable section

universe u v x y

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-- The algebraic closure of the residue field realizes any scheme point as a jet. -/
private lemma geometric_point {k : Type u} [Field k] {J : Type} {N : ℕ}
    (q : space k J N) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (φ : k →+* K) (z : J × Fin N → K),
      point φ z = q := by
  let p : PrimeSpectrum (MvPolynomial (J × Fin N) k) := q
  let K := AlgebraicClosure p.asIdeal.ResidueField
  let i := algebraMap p.asIdeal.ResidueField K
  let g := i.comp (algebraMap (MvPolynomial (J × Fin N) k) p.asIdeal.ResidueField)
  let φ := g.comp MvPolynomial.C
  let z := g ∘ MvPolynomial.X
  have h : MvPolynomial.eval₂Hom φ z = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact MvPolynomial.eval₂Hom_C φ z c
    · intro j
      exact MvPolynomial.eval₂Hom_X' φ z j
  refine ⟨K, inferInstance, inferInstance, φ, z, PrimeSpectrum.ext ?_⟩
  change RingHom.ker (MvPolynomial.eval₂Hom φ z) = p.asIdeal
  rw [h]
  exact (RingHom.ker_comp_of_injective _ i.injective).trans (Ideal.ker_algebraMap_residueField _)

/-- Evaluate the base discriminant polynomial using any compatible generators. -/
private lemma eval_discriminant {k K ι X Y : Type*} [Field k] [Field K] [Finite ι]
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : RootDatum ι X Y} [Finite P.weylGroup] {φ : k →+* K}
    {F : ToralGenerators k P} {G : ToralGenerators K P} (h : CompatibleGenerators φ F G)
    (a : Fin (finrank ℤ X) → PowerSeries K) :
    MvPolynomial.eval₂ (PowerSeries.C.comp φ) a (F.equiv.symm (rootDiscriminant k P)) =
      invariantArc G a (rootDiscriminant K P) := by
  let _ := φ.toAlgebra
  have he := (generatorExtension k K φ ι X Y P F).2 G h (F.equiv.symm (rootDiscriminant k P))
  rw [AlgEquiv.apply_symm_apply, invariantScalarMap_discriminant] at he
  change _ = MvPolynomial.aeval a (G.equiv.symm (rootDiscriminant K P))
  rw [G.equiv.symm_apply_eq.mpr he.symm, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rfl

private lemma truncate_map_lift {A B J : Type*} [CommRing A] [CommRing B] {N : ℕ}
    (f : A →+* B) (z : J × Fin N → A) :
    truncate N (fun j => PowerSeries.map f (lift z j)) = f ∘ z := by
  funext ji
  exact (PowerSeries.coeff_map f _ _).trans (congrArg f (congrFun (AffineJet.truncate_lift z) ji))

/-- Evaluation on an arc over a ring commutes with passage to either fibre. -/
private lemma map_eval {k A K J : Type*} [Field k] [CommRing A] [Field K]
    (D : MvPolynomial J k) (φ : k →+* A) (a : J → PowerSeries A) (f : A →+* K) :
    PowerSeries.map f (MvPolynomial.eval₂ (PowerSeries.C.comp φ) a D) =
      MvPolynomial.eval₂ (PowerSeries.C.comp (f.comp φ)) (fun i => PowerSeries.map f (a i)) D := by
  have hc : (PowerSeries.map f).comp (PowerSeries.C.comp φ) = PowerSeries.C.comp (f.comp φ) :=
    RingHom.ext fun r => PowerSeries.map_C f (φ r)
  rw [MvPolynomial.eval₂_comp_left, hc]
  rfl

/-- Equal orders in both fibres make the generic leading coefficient a unit. -/
private lemma unit_of_orders {K : Type*} [Field K] (R : ValuationSubring K) (d : ℕ)
    (s : PowerSeries R) (hg : (PowerSeries.map R.subtype s).order = ↑d)
    (hr : (PowerSeries.map (IsLocalRing.residue R) s).order = ↑d) :
    UnitLeadingTerm R d (PowerSeries.map R.subtype s) := by
  obtain ⟨hne, hzero⟩ := PowerSeries.order_eq_nat.mp hg
  refine ⟨hzero, hne, ?_⟩
  have h := (PowerSeries.order_eq_nat.mp hr).1
  rw [PowerSeries.coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit] at h
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have hi : (R.subtype (PowerSeries.coeff d s))⁻¹ = R.subtype b := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, hb, map_one]
  rw [PowerSeries.coeff_map, hi]
  exact ⟨(PowerSeries.coeff d s).property, b.property⟩

/-- At level `N > 2e`, the jet image of a nonempty stratum is closed in the
locus of its discriminant order and realizes the stratum. -/
theorem stratumClosed : StratumClosedStatement.{u, v, x, y} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hgood F w ζ m hζ hne N hN Z D
  let a := hne.choose
  have hd := (stratumDiscriminant k ι X Y P F w ζ m a hne.choose_spec).2
  have hi := (stratumIndex_spec k ι X Y P b hgood F w ζ m hζ hne).1
  have hdN : Local.discriminantOrder (invariantArc F a) < N := by
    apply lt_of_le_of_lt _ hN
    apply Nat.le_of_mul_le_mul_left _ (orderOf_pos w)
    rw [hd, ← Nat.mul_assoc, Nat.mul_comm (orderOf w) 2, hi]
    exact Nat.le_add_right _ _
  let d : Fin N := ⟨_, hdN⟩
  have hj := stratumJets k ι X Y P b hgood F w ζ m hζ hne N hN
  have hD := orderLocus_spec k _ N D d
  have hmem (K : Type u) [Field K] [IsAlgClosed K] (φ : k →+* K)
      (G : ToralGenerators K P) (hG : CompatibleGenerators φ F G) (a') :
      a' ∈ rootStratum G w (φ ζ) m ↔ point φ (truncate N a') ∈ Z :=
    (geometricJets k K φ ι X Y P b hgood F G hG w ζ m hζ).2 hne N hN a'
  have hsub : Z ⊆ orderLocus N D d := by
    intro q hq
    obtain ⟨K, _, _, φ, z, rfl⟩ := geometric_point q
    obtain ⟨G, hG, -⟩ := (generatorExtension k K φ ι X Y P F).1
    have hz : lift z ∈ rootStratum G w (φ ζ) m :=
      (hmem K φ G hG _).mpr (by rwa [truncate_lift])
    obtain ⟨hreg, hdeg⟩ := stratumDiscriminant K ι X Y P G w (φ ζ) m _ hz
    have he : Local.discriminantOrder (invariantArc G (lift z)) = d.val :=
      Nat.eq_of_mul_eq_mul_left (orderOf_pos w) (hdeg.trans hd.symm)
    rw [← truncate_lift z, (hD.2 K φ (lift z))]
    rw [eval_discriminant hG, ← he]
    exact (PowerSeries.coe_toNat_order hreg).symm
  have hclosed : IsClosed (Subtype.val ⁻¹' Z : Set (orderLocus N D d)) ∧ IsLocallyClosed Z := by
    apply valuativeClosed k _ N Z _ hj.2.1 hD.1 hsub
    intro K _ _ R φ z hgen hres
    let L := IsLocalRing.ResidueField R
    let ψ := IsLocalRing.residue R
    have : IsAlgClosed L := LocalGalois.residue_isAlgClosed R
    obtain ⟨G, hG, -⟩ := (generatorExtension k K (R.subtype.comp φ) ι X Y P F).1
    obtain ⟨H, hH, -⟩ := (generatorExtension k L (ψ.comp φ) ι X Y P F).1
    let s := MvPolynomial.eval₂ (PowerSeries.C.comp φ) (lift z) D
    have hu : UnitLeadingTerm R d.val (PowerSeries.map R.subtype s) := by
      apply unit_of_orders
      · rw [map_eval, ← hD.2 K, truncate_map_lift]
        exact hsub hgen
      · rw [map_eval, ← hD.2 L, truncate_map_lift]
        exact hres
    rw [map_eval, eval_discriminant hG] at hu
    rw [← truncate_map_lift ψ z, ← hmem L _ H hH]
    refine stratumSpecialization k K L R φ ψ ι X Y P b hgood F G H hG hH w ζ m (lift z) ?_ d.val hu
    apply (hmem K _ G hG _).mpr
    rw [truncate_map_lift]
    exact hgen
  exact ⟨⟨hj.1, hclosed.2, hj.2.2.2.1⟩, d, hd, hsub, hclosed.1⟩

end Langlands.Ngo.DeltaCodimension
