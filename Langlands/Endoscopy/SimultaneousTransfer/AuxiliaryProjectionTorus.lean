import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

universe u

/-- A point of a connected reductive group over an algebraically closed field
whose conjugation preserves a Borel pair lies in the torus of that pair. -/
theorem mem_torus_of_preserves_borelPair {K : Type u} [Field K] [IsAlgClosed K]
    {G B : GroupScheme (Spec (CommRingCat.of K))}
    {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (hG : IsConnectedReductive G) {i : B ⟶ G} {j : T.toGrp ⟶ G} (hij : IsBorelPair i j)
    (s : rationalPoints G) (e : B ≅ B) (d : T.toGrp ≅ T.toGrp)
    (he : i ≫ (G.innerIso s).hom = e.hom ≫ i) (hd : j ≫ (G.innerIso s).hom = d.hom ≫ j) :
    ∃ t : rationalPoints T.toGrp, s = t ≫ j.hom.hom := by
  obtain ⟨hi, hj, f, hf⟩ := hij
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let δ : T ≅ T :=
    { hom := Additive.ofMul d.hom
      inv := Additive.ofMul d.inv
      hom_inv_id := congrArg Additive.ofMul d.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul d.inv_hom_id }
  have hn : s ∈ normalizerPoints j := ⟨δ, hd⟩
  have hc : s ∈ centralizerPoints j :=
    (weylBorelSimplyTransitive K G T j hj B i hi
      (SubgroupFunctor.range_le_of_factor f hf)).2.2 s hn (by
        rw [he, SubgroupFunctor.range_iso_comp])
  have hs := (mem_torusCentralizer_base_iff j s).mpr ((mem_centralizerPoints j).mp hc)
  rw [maximalTorusCentralizer K G hG T j hj] at hs
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hs
  exact ⟨t, ht.symm⟩

end Langlands.Endoscopy.SimultaneousTransfer
