import Langlands.Correspondence.Laumon.ProPCoverComparison
import Langlands.AlgebraicGeometry.FiniteEtaleGaloisLevels
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.TorsorCoefficients

/-!
# Proof of `AffineEtaleFundamentalGroupCohomologyStatement`

For a connected affine scheme `Z` on which the prime `p` vanishes and a geometric point `z`,
the étale cohomology `Hᵠ(Z_ét, ℤ/p)` is compared with the continuous cohomology of
`π₁(Z, z) = Aut (fiber z)` with coefficients `𝔽_p` degree by degree: in degree `0` both are
`ℤ/p`, in degree `1` both are the continuous characters of `π₁(Z, z)` with values in `ℤ/p`, and in
degrees `≥ 2` both vanish.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PreGaloisCategory

namespace Langlands.Henniart.Laumon

/-- The invariants of a trivial representation are the whole representation. -/
def invariantsTrivialAddEquiv {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]
    [TopologicalSpace k] [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul k V] :
    (ContRepresentation.trivial k G V).invariants ≃+ V where
  toFun v := v.1
  invFun v := ⟨v, fun _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Composition with a topological group isomorphism `G ≃ₜ* H` identifies the continuous
characters of `H` and of `G`. -/
def continuousMonoidHomCongrLeft {G H M : Type*} [Group G] [Group H] [CommGroup M]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M] [IsTopologicalGroup M]
    (e : G ≃ₜ* H) : Additive (H →ₜ* M) ≃+ Additive (G →ₜ* M) where
  toFun χ := Additive.ofMul ((Additive.toMul χ).comp (ContinuousMonoidHom.toContinuousMonoidHom e))
  invFun χ :=
    Additive.ofMul ((Additive.toMul χ).comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm))
  left_inv χ := by
    ext h
    simp
  right_inv χ := by
    ext g
    simp
  map_add' _ _ := rfl

/-- **`𝔽_p`-cohomology of connected affine schemes** (Katz 1986, Lemma (1.4.3), p. 79). -/
theorem affineEtaleFundamentalGroupCohomology :
    AffineEtaleFundamentalGroupCohomologyStatement.{u} := by
  intro p _ Z _ _ hp Ω _ _ z
  have hvan : ∀ q : ℕ, 2 ≤ q → Subsingleton (continuousCohomology.{0, u + 1, 0} q (TopRep.of
      (ContRepresentation.trivial (ZMod p) (Aut (Scheme.FiniteEtale.fiber z))
        (ULift.{u + 1} (ZMod p))))) := by
    intro q hq
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
    exact FiniteEtaleGalois.subsingleton_continuousCohomology_fiber z hp n
  refine ⟨fun q => ?_, hvan⟩
  match q with
  | 0 =>
    obtain ⟨e⟩ := Z.nonempty_addEquiv_sheafH_zero_constantZMod p
    let A := TopRep.of
      (ContRepresentation.trivial (ZMod p) (Aut (Scheme.FiniteEtale.fiber z))
        (ULift.{u + 1} (ZMod p)))
    let i : continuousCohomology.{0, u + 1, 0} 0 A ≃L[ZMod p] A.ρ.invariants :=
      (ContinuousCohomology.zeroIso A).toContinuousLinearEquiv
    exact ⟨e.trans (AddEquiv.ulift.symm.trans
      ((invariantsTrivialAddEquiv.symm.trans i.toLinearEquiv.toAddEquiv.symm)))⟩
  | 1 =>
    obtain ⟨G, x, hG⟩ := Scheme.FiniteEtale.exists_isFundamentalGroup z
    let M := ULift.{u + 1} (ZMod p)
    let E₁ : Sheaf.H (Z.constantZMod p) 1 ≃+ Additive (G →ₜ* Multiplicative M) :=
      { Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom M z G with
        map_add' := Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom_add M z G }
    let E₂ := continuousMonoidHomCongrLeft (M := Multiplicative M)
      (toAutContinuousMulEquiv (Scheme.FiniteEtale.fiber z) G)
    let E₃ := HomogeneousCochain.oneAddEquivOfTrivial.{0, u + 1, 0}
      (X := TopRep.of (ContRepresentation.trivial (ZMod p) (Aut (Scheme.FiniteEtale.fiber z)) M))
      (fun _ _ => rfl)
    exact ⟨E₁.trans (E₂.symm.trans E₃.symm)⟩
  | n + 2 =>
    have : Subsingleton (Sheaf.H (Z.constantZMod p) (n + 2)) :=
      Z.subsingleton_sheafH_constantZMod_of_isAffine p hp (n + 2) (by omega)
    have := hvan (n + 2) (by omega)
    let _ := uniqueOfSubsingleton (0 : Sheaf.H (Z.constantZMod p) (n + 2))
    let _ := uniqueOfSubsingleton (0 : continuousCohomology.{0, u + 1, 0} (n + 2) (TopRep.of
      (ContRepresentation.trivial (ZMod p) (Aut (Scheme.FiniteEtale.fiber z))
        (ULift.{u + 1} (ZMod p)))))
    exact ⟨AddEquiv.ofUnique⟩

end Langlands.Henniart.Laumon
