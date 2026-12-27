import Langlands.Endoscopy.Weighted.RaoCover

/-! # The finite cover of the moving quotient from thirteen intermediate statements

`RaoCover.raoCover_of` derives `RaoCoverStatement` from the statements on the
radical coordinates, the Levi chart, the orbit domain, the realization and
presentation of the density, the joint coordinates, the inversion of the
radical substitution, the chamber paths and heights, the graded walls, the
terminal matching, the density gallery and the component sum. -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

universe t e u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

open _root_.CategoryTheory Langlands.AlgebraicGeometry.PointTopology
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

universe m
variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}

namespace RaoCover

/-- On a coordinate space with an empty index set, additive Haar measure has
total mass one: the normalizing positive compact set is the whole space. -/
private theorem haar_point {α : Type} [Fintype α] (h : IsEmpty α) :
    (Measure.addHaar : Measure (α → F)) Set.univ = 1 := by
  let K : TopologicalSpace.PositiveCompacts (α → F) := Classical.arbitrary _
  have hu : (K : Set (α → F)) = Set.univ := by
    obtain ⟨x,hx⟩ := K.nonempty
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  rw [← hu]
  exact Measure.addHaarMeasure_self

/-- The measured orbit data on the domain `O`, with the same index set for the
two additive variables, additive Haar measure on both and the zero test on a
one-point compact parameter. -/
private def package {α : Type} [Fintype α]
    (sh : ContinuousAt (fun b => (R.a b : rationalPoints R.G)) 1)
    (e : (((α → F) × (α → F)) × RationalPoint.unipotent R.χ) ≃ᵐ ((α ⊕ α) ⊕ Fin R.n → F))
    (hf : Continuous e) (hi : Continuous e.symm) (O : Set (α → F)) (hO : IsOpen O)
    (ζ : (α → F) → RationalPoint.levi R.χ)
    (compat : ∀ x, R.Compatible (ζ x))
    (closed : IsClosedEmbedding (fun p : (α → F) × RationalPoint.unipotent R.χ =>
      (ζ p.1 : rationalPoints R.G) * p.2.val))
    (du : Measure (RationalPoint.unipotent R.χ)) [du.IsHaarMeasure] [SigmaFinite du]
    (dz : Measure (((α ⊕ α) ⊕ Fin R.n) → F)) [dz.IsAddHaarMeasure]
    (vol : MeasurePreserving e ((Measure.addHaar.prod Measure.addHaar).prod du) dz)
    (expansion : ∃ a : F, 1 < ‖a‖ ∧ Set.MapsTo (fun x => a • x) O O)
    (pol : MvPolynomial α F) (nz : ∃ x ∈ O, MvPolynomial.eval x pol ≠ 0)
    (pt : IsEmpty α → ∀ x, raoDensity O pol x = 1) : RaoData.{t,m} R where
  α := α
  β := α
  J := ((α ⊕ α) ⊕ Fin R.n)
  dx := Measure.addHaar
  τ := Measure.addHaar
  O := O
  P := pol
  isOpen := hO
  nonzero := nz
  dilation := fun h => ⟨h, expansion⟩
  point := fun h => ⟨h, fun x => (pt h x).trans (haar_point (F := F) h).symm⟩
  ξ := ζ
  compatible := fun x _ => compat x
  closed := closed
  shift := sh
  du := du
  e := e
  forward := hf
  inverse := hi
  dz := dz
  volume := vol
  Y := PUnit.{m+1}
  dy := 0
  κ := 0
  measurable := measurable_zero
  bounded := ⟨0, fun _ => by simp⟩
  h := 0
  smooth := IsLocallyConstant.zero
  compact := HasCompactSupport.zero

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The finite cover of the moving quotient follows from the graded walls,
the chamber paths and heights, the inversion of the radical substitution, the
radical coordinates, the Levi chart, the orbit domain, the realization, the
presentation, the terminal matching, the component sum, the joint
coordinates and the density gallery. -/
theorem raoCover_of (walls : GradedWallsStatement.{t,e,u,v,w,z})
    (chambers : RaoChambersStatement.{e}) (heights : RaoHeightsStatement.{t,e,u,v,w,z})
    (inverse : RaoInverseStatement.{t}) (coord : RaoRadicalStatement.{t})
    (levi : RaoLeviStatement.{t,u,v,w,z}) (domain : RaoDomainStatement.{t,w,z})
    (realize : RaoRealizationStatement.{t,u,v,w,z})
    (pres : RaoPresentationStatement.{t,max u w,u,v,w,z})
    (term : RaoTerminalStatement.{t,max u w,u,v,w,z})
    (comp : DensityComponentsStatement.{t,max u w,e,u,v})
    (chart : DensityChartStatement.{t,max u w})
    (gallery : DensityGalleryStatement.{t,max u w,e,u,v,w,z}) :
    RaoCoverStatement.{t,e,u,v,w,z} := by
  intro F _ _ _ _ _ I _ S G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _
    B C A H δ Q _ P A₀ le ν hcpt hd hp ker lc unit smooth cpt hgeo₀
  obtain ⟨R,_,j,d₀,sh,cl,radical,⟨E,_,_,_,Φ,a,P₀,H₀,hΦ,ha,height,hgeo⟩,
    G₀,_,_,_,χ,X₀,β,α,_,i,k,p₀,f,o,y₀,L,dl,sy,nd,li,inv,tr,inj,im,kL,kC,hexp,ho₀,hy,
    hL,_,fac,inside,norm,facj,cen,shift⟩ := hgeo₀
  obtain ⟨Exp,hExp,vcoord⟩ := coord R
  obtain ⟨coord,hf₀,hi₀,hconcat,hvol⟩ := vcoord α α
  have sub : LinearMap.range i ≤ RationalLie.weightsFrom χ 1 := by
    rw [im]
    exact iSup_le fun n => iSup_le fun h => le_iSup_of_le n (le_iSup_of_le (by omega : 1 ≤ n) le_rfl)
  obtain ⟨s,du,rad,hu,su,meas,comm,E₀,ζ,hE,hζ,compat,closed,emb,rep⟩ :=
    levi (R := R) χ i inj sub k kL kC Q.D.P f j o cl facj cen radical
  let ξ := fun x => C.right o (f (E₀ x))
  have repr : ∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ x,
      q⁻¹ • X₀ = i x → ξ x = C.conj (f q) y₀ := by
    rw [ho₀]
    exact fun q _ => rep X₀ p₀ hexp q
  obtain ⟨dz,hz,vol⟩ := hvol Measure.addHaar Measure.addHaar du
  obtain ⟨hO, expansion, h⟩ := domain χ X₀ β sy nd li inv tr i inj im
  obtain ⟨orb,hN,pol,nz,pt,lin⟩ := h f C y₀ ξ repr
  let U₀ := package.{t,max u w} sh coord hf₀ hi₀ (raoDomain χ X₀ i) hO ζ compat closed du dz vol expansion pol nz pt
  obtain ⟨c,_,V,Z,hj₀,_,_,_,_,_,hs₀,_,_⟩ :=
    realize Q.D U₀ P y₀ hy _ L hN hL dl fac inside norm ξ orb lin j (Q.D.P.j o) cl cen emb comm s meas rad
      d₀ shift ker lc unit smooth cpt
  have hs : Function.Surjective V.s := hs₀.symm ▸ s.surjective
  obtain ⟨_,W,T,J,hj,_,hr,hk,_,hf,_⟩ := pres Z
  obtain ⟨q⟩ := chart W.data
  obtain ⟨L₀,D₀,hneg,halg,hnorm,hweight,hwalls,hg⟩ := hgeo (q.chart 0)
  have hcoarse := fun g => chambers.2 E Φ a hΦ ha (H₀ g) (height.positive g)
  choose G₁ hG₁ using hcoarse
  obtain ⟨y,_,hy,hpoly⟩ := inverse (R := R) hd Exp hExp χ i inj sub k E₀ ζ hE hζ compat α
  obtain ⟨d,hout⟩ := hpoly D₀.Λ D₀.κ (fun ω g => D₀.rep ω g (D₀.v ω)) halg
  let L : (q.chart d).LeviData Φ a := { L₀ with G := fun l _ _ n => G₁ (j n.val) l }
  let D : OrbitChart.ExtremalData L := { D₀ with }
  let p := fun (ω : D.Λ) b z => D.rep ω (Exp (y b z)).val⁻¹ (D.v ω)
  have htri : ∀ ω, TriangularOutput (positions F S) d (fun i b z => p ω b z i) :=
    fun ω => (hout ω).1
  have hpull : ∀ b ∈ positions F S, ∀ x z n ω,
      p ω b (coord ((x,z),radicalChange R.χ (R.a b * ζ x) n)) = D.rep ω n.val⁻¹ (D.v ω) := by
    intro b hb x z n ω
    have he : ∀ v, coord ((x,z),v) = Sum.elim (Sum.elim x z) (Exp.symm v) := by
      intro v
      simpa only [Homeomorph.apply_symm_apply] using hconcat x z (Exp.symm v)
    dsimp only [p]
    rw [he, hy b hb x z n]
  have hht : T.Heights D p := by
    refine ⟨fun n => H₀ (j n.val), fun n => height.positive _, fun n _ _ l => hG₁ _ l,hnorm,?_⟩
    filter_upwards [self_mem_nhdsWithin, hweight] with b hb hw
    have hinv := heights.1 Q.D.P E Φ a hΦ ha P₀ H₀ height L.Ω L.α L.roots (parameters L.χ L.c b)
    refine ⟨?_,fun n => by rw [hj, hj₀]; exact hw _⟩
    refine Eventually.of_forall fun x => Eventually.of_forall fun n =>
      ⟨fun _ z ω => hpull b hb x z n ω, ?_, ?_⟩
    · rw [hr,hw,hw]
      exact hinv.1 (V.r x) _
    · intro y
      rw [hk,hw,hw]
      exact hinv.2 _ (V.k y)
  have halong : J.Along Q D p := by
    intro ω
    obtain ⟨T',hT',i,hi',hdom⟩ := hg ω
    have ho : ∀ r, (D.order ω r : ℝ) = D.weight ω (∑ i with D.q i = r ∧ L.α i ∈ T',
        L.c i • restrictedRoot a (L.α i)) := by
      rw [hi']
      exact D.pairing T' hT' i
    have hrange : ∀ u : Q.D.P.U, ∃ z : F, Real.exp (-D.weight ω (H₀ u.val T') / D.s) = ‖z‖ := by
      intro u
      have hu' : u.val ∈ (RationalPoint.unipotent R.χ).map j := radical ▸ u.property
      obtain ⟨g,hg,hj⟩ := Subgroup.mem_map.mp hu'
      let n : RationalPoint.unipotent R.χ := ⟨g,hg⟩
      let v := D.rep ω n.val⁻¹ (D.v ω)
      obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) Finset.univ_nonempty
      refine ⟨v k, Eq.trans (b := ‖v‖) ?_ ?_⟩
      · apply (Real.rpow_left_inj (Real.exp_pos _).le (norm_nonneg _) D.positive.ne').mp
        rw [← Real.exp_mul, div_mul_cancel₀ _ D.positive.ne', ← hj]
        unfold v
        rw [hi']
        exact (hnorm n T' hT' i).symm
      · exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => hk l (Finset.mem_univ l))
          (norm_le_pi_norm v k)
    obtain ⟨Γ,N,r,o,h₀,h₁,h₂,h₃,h₄,hend'⟩ := heights.2 Q E Φ a hΦ ha P₀ T' H₀ height hT'
      L.Ω D.B L.α L.c D.q D.ψ (D.weight ω) D.s (D.order ω) D.positive hneg D.avoid ho
      (walls Q Φ a P₀ H₀ height L.α L.c D.q D.ψ D.s D.positive D.avoid hwalls T' hT' (D.weight ω) hdom hrange)
    have hend : ∀ n : RationalPoint.unipotent R.χ, ‖D.rep ω n.val⁻¹ (D.v ω)‖ =
        Γ.v (Fin.last Γ.length) (Z.j n.val) := by
      intro n
      apply (Real.rpow_left_inj (norm_nonneg _) (Γ.pos _ _).le D.positive.ne').mp
      rw [hend',hj₀,hi']
      exact hnorm n T' hT' i
    have hmeas : ∀ b, Measurable (fun x => ‖p ω b x‖) := fun b => ((hout ω).2 b).norm.measurable
    have h₅ : ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂U₀.ν, x ∈ W.T →
        ∀ n z, ‖p ω b (coord ((x,z),radicalChange R.χ (R.a b * ζ x) n))‖ =
          Γ.v (Fin.last Γ.length) (Z.j n.val) := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact Eventually.of_forall fun x _ n z => (congrArg (‖·‖) (hpull b hb x z n ω)).trans (hend n)
    obtain ⟨g,mg,hm,ht⟩ := term.2 Q Z J hf hs hp Γ h₀ (fun b x => ‖p ω b x‖) h₅
    exact ⟨hmeas,g,Γ,N,r,o,mg,hm,h₁,h₂,h₃,h₄,ht⟩
  obtain ⟨hden, _, hb, _⟩ := gallery hd hΦ ha D p htri Q J halong
  have hjc : Continuous T.j := hj.symm ▸ Z.closed.continuous
  have hkc : Continuous T.k := by
    rw [hk]
    exact continuous_subtype_val.comp Z.continuous
  exact comp.2 hcpt T hjc hkc hΦ ha D p hht hden hb

end RaoCover

end Langlands.Endoscopy.Weighted.Unramified
