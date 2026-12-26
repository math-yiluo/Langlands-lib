import Langlands.Endoscopy.Weighted.DiagramTwistedPoint
import Langlands.Endoscopy.Weighted.TransportedTwistProof
import Langlands.Endoscopy.Weighted.IntegralFixedProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.Endoscopy.Weighted.ScalarHeights
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Batteries.Tactic.OpenPrivate

/-! # The tame point of the twisted hyperspecial coset: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry SemidirectProduct
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField

universe u v

namespace DiagramTwistedPointProof

set_option backward.isDefEq.respectTransparency false

section Semidirect

variable {G : Type*} [Group G]

/-- The map `(a, φ) ↦ Int(a) ∘ φ` from the holomorph to the automorphism group. -/
def adjointHom : G ⋊[MonoidHom.id (MulAut G)] MulAut G →* MulAut G :=
  SemidirectProduct.lift (MulAut.conj (G := G)) (MonoidHom.id _) (fun ψ => by
    ext a x
    simp [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv])

theorem adjointHom_inl_mul_inr (a : G) (φ : MulAut G) :
    adjointHom (inl a * inr φ : G ⋊[MonoidHom.id (MulAut G)] MulAut G) =
      MulAut.conj a * φ := by
  simp [adjointHom]

end Semidirect

section Points

variable {R : CommRingCat.{u}} {G H L : GroupScheme (Spec R)} (A : CommAlgCat.{u} R)

theorem points_comp (f : G ⟶ H) (g : H ⟶ L) (x : G.affinePoints A) :
    G.affinePointsTarget (f ≫ g) A x =
      H.affinePointsTarget g A (G.affinePointsTarget f A x) := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

theorem points_id (x : G.affinePoints A) : G.affinePointsTarget (𝟙 G) A x = x := by
  rw [affinePointsTarget_apply]
  exact (congrArg (x ≫ ·) (Grp.id_hom_hom _)).trans (Category.comp_id x)

/-- Powers of an automorphism act on points by the powers of its action. -/
theorem points_pow (α : Aut G) (φ : MulAut (G.affinePoints A))
    (h : φ.toMonoidHom = G.affinePointsTarget α.asIso.hom A) (k : ℕ) (x : G.affinePoints A) :
    (φ ^ k) x = G.affinePointsTarget (α ^ k).asIso.hom A x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (points_id A x).symm
  | succ k ih =>
    rw [pow_succ, pow_succ, MulAut.mul_apply, ih]
    change _ = G.affinePointsTarget (α.asIso.hom ≫ (α ^ k).asIso.hom) A x
    rw [points_comp]
    congr 1
    exact DFunLike.congr_fun h x

end Points

section Density

variable {F : Type u} [Field F]

/-- Homomorphisms out of a smooth group scheme into an affine one are determined by
their values on points over the separable closure. -/
theorem hom_ext_sepClosure {H G : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom]
    [IsAffineHom G.X.hom] {f g : H ⟶ G}
    (h : ∀ x, H.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) x =
      H.affinePointsTarget g (CommAlgCat.of F (SeparableClosure F)) x) : f = g := by
  let K := SeparableClosure F
  have : Smooth (baseChanged F K H).X.hom := by
    change Smooth (Limits.pullback.snd H.X.hom (baseMap F K))
    infer_instance
  have : IsAffineHom (baseChanged F K G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  have : IsReduced (baseChanged F K H).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (baseChanged F K H).X.hom
  have hP : ((GroupScheme.baseChange (baseMap F K)).map f).hom.hom =
      ((GroupScheme.baseChange (baseMap F K)).map g).hom.hom := by
    refine Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
      (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
        K _) ?_
    intro p
    apply (baseChangeCoeffEquiv F K G).injective
    have h1 := baseChangeCoeffEquiv_map F K f p
    have h2 := baseChangeCoeffEquiv_map F K g p
    rw [rationalPoints.map_apply] at h1 h2
    rw [h1, h2, h]
  have : Surjective (baseMap F K) := (fieldExtension_fpqc F K).1
  have : Flat (baseMap F K) := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact (baseMap F K) := (fieldExtension_fpqc F K).2.2
  apply Grp.hom_ext
  apply (Over.pullback (baseMap F K)).map_injective
  exact hP

end Density

section Tori

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

open private Langlands.Endoscopy.Weighted.LeviExtension.map_map from
  Langlands.Endoscopy.Weighted.ScalarHeights

/-- On coefficient points, a morphism over `K` intertwining two homomorphisms up to an
inner automorphism is conjugation by the point of that automorphism. -/
theorem conj_points {G₁ G₂ M : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G₁ ⟶ baseChanged F K G₂) (j : G₁ ⟶ M) (j₀ : G₂ ⟶ M)
    (s : rationalPoints (baseChanged F K M))
    (h : f ≫ (GroupScheme.baseChange (baseMap F K)).map j₀ =
      (GroupScheme.baseChange (baseMap F K)).map j ≫ ((baseChanged F K M).innerIso s).hom)
    (x : G₁.affinePoints (CommAlgCat.of F K)) :
    G₂.affinePointsTarget j₀ (CommAlgCat.of F K) (diagramExtensionPoints f x) =
      baseChangeCoeffEquiv F K M s * G₁.affinePointsTarget j (CommAlgCat.of F K) x *
        (baseChangeCoeffEquiv F K M s)⁻¹ := by
  obtain ⟨z, rfl⟩ := (baseChangeCoeffEquiv F K G₁).surjective x
  change G₂.affinePointsTarget j₀ _ (baseChangeCoeffEquiv F K G₂ (rationalPoints.map f
    ((baseChangeCoeffEquiv F K G₁).symm (baseChangeCoeffEquiv F K G₁ z)))) = _
  rw [MulEquiv.symm_apply_apply, ← baseChangeCoeffEquiv_map, ← baseChangeCoeffEquiv_map,
    Langlands.Endoscopy.Weighted.LeviExtension.map_map, h, ← Langlands.Endoscopy.Weighted.LeviExtension.map_map, rationalPoints_map_innerIso]
  change baseChangeCoeffEquiv F K M (s * _ * s⁻¹) = _
  rw [map_mul, map_mul, map_inv]

end Tori

section Twist

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {X : Type v}
  {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- Moving a rational origin by a rational point composes its automorphism with the
inner automorphism of that point. -/
theorem action_coordinate {o : X} {β : Aut G}
    (hβ : (B.ad o).toMonoidHom =
      G.affinePointsTarget β.asIso.hom (CommAlgCat.of F (SeparableClosure F)))
    (h : rationalPoints G) :
    (B.ad (B.left (twistRationalMap F G h) o)).toMonoidHom =
      G.affinePointsTarget (β.asIso.hom ≫ (G.innerIso h).hom)
        (CommAlgCat.of F (SeparableClosure F)) := by
  have hc : G.constantPoint h ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F (SeparableClosure F)))) = twistRationalMap F G h := by
    apply Over.OverMorphism.ext
    change baseMap F (SeparableClosure F) ≫ h.left =
      baseMap F (SeparableClosure F) ≫ (rationalCoeffEquiv F G h).left
    rw [rationalCoeffEquiv_left]
  apply MonoidHom.ext
  intro x
  rw [B.ad_left, affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, hc]
  change twistRationalMap F G h * (B.ad o).toMonoidHom x * _ = _
  rw [hβ, affinePointsTarget_apply]

/-- If an automorphism `θ` acts on separable-closure points by `φ`, then `θ ^ k = 1`
forces `φ ^ k = 1`. -/
theorem pow_eq_one_of_points (φ : MulAut (G.affinePoints (CommAlgCat.of F (SeparableClosure F))))
    (θ : Aut G)
    (h : φ.toMonoidHom = G.affinePointsTarget θ.asIso.hom (CommAlgCat.of F (SeparableClosure F)))
    {k : ℕ} (hk : θ ^ k = 1) : φ ^ k = 1 := by
  refine MulEquiv.ext fun x => ?_
  rw [points_pow _ θ φ h k x, hk, MulAut.one_apply]
  exact points_id _ x

/-- Conversely, for a smooth affine group, `φ ^ k = 1` forces `θ ^ k = 1`. -/
theorem aut_pow_eq_one [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (φ : MulAut (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))) (θ : Aut G)
    (h : φ.toMonoidHom = G.affinePointsTarget θ.asIso.hom (CommAlgCat.of F (SeparableClosure F)))
    {k : ℕ} (hk : φ ^ k = 1) : θ ^ k = 1 := by
  refine Aut.ext (Iso.ext (hom_ext_sepClosure fun x => ?_))
  rw [← points_pow _ θ φ h k x, hk, MulAut.one_apply]
  exact (points_id _ x).symm

end Twist

end DiagramTwistedPointProof

namespace DiagramTwistedPointProof

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The point `s(ρ)δ` lies in the rational hyperspecial coset of the origin `xδ`, has
prime-to-`p` order in the holomorph, and its action is tame, integral and restricts to
`β` on `S`. -/
theorem exists_point [IsAffineHom D.G.X.hom] (hb : WaldspurgerGroupBound F D.G)
    {Z : DiagramCentralCocycle D} {X : Type v} {B : TwistedSpace (D.G.affinePoints 𝔸) X}
    (O : DiagramOrigin Z B) {ε : D.H.affinePoints 𝔸} {P : DiagramIntegralPair D ε}
    (A : DiagramTorsionPoint Z P) :
    Nonempty (DiagramTwistedPoint O A) := by
  have : Smooth D.G.X.hom := D.redG.smooth
  have : Smooth P.S.toGrp.X.hom := P.maxS.1.smooth
  -- The point `s(ρ)` and its rational integral coordinate in the origin chart.
  let ρs := affinePointsTarget P.S.toGrp P.s 𝔸 A.ρ
  obtain ⟨y, hyM, hy⟩ := A.integral O.x O.unit O.rational
  have hη : B.left ρs O.δ = B.left (twistRationalMap F D.G y) (B.left O.x O.δ) := by
    change B.left (affinePointsTarget P.S.toGrp P.s 𝔸 A.ρ) O.δ = _
    rw [hy, B.mul_left]
  -- The geometric action of the origin `δ`.
  have hφ (g : D.G.affinePoints 𝔸) :
      B.ad O.δ g = D.G.affinePointsTarget D.θ.asIso.hom 𝔸 g :=
    DFunLike.congr_fun O.action g
  have hφs (x : affinePoints P.S.toGrp 𝔸) :
      B.ad O.δ (affinePointsTarget P.S.toGrp P.s 𝔸 x) =
        affinePointsTarget P.S.toGrp P.s 𝔸 (affinePointsTarget P.S.toGrp P.β.asIso.hom 𝔸 x) := by
    rw [hφ, ← points_comp, P.restrict, points_comp]
  -- The automorphism of `η = s(ρ)δ`.
  let α : Aut D.G := Aut.of (O.originAut.asIso ≪≫ D.G.innerIso y)
  have hα : (B.ad (B.left ρs O.δ)).toMonoidHom = D.G.affinePointsTarget α.asIso.hom 𝔸 := by
    rw [hη]
    exact action_coordinate O.originAction y
  have hαpt (g : D.G.affinePoints 𝔸) :
      D.G.affinePointsTarget α.asIso.hom 𝔸 g = ρs * B.ad O.δ g * ρs⁻¹ := by
    rw [← DFunLike.congr_fun hα g]
    change B.ad (B.left ρs O.δ) g = _
    rw [B.ad_left]
    rfl
  -- Periods of `θ` and of `ρ`.
  obtain ⟨n, hn, hnp, hθ⟩ := O.tame
  obtain ⟨r, hr, hrp, hρ⟩ := A.tame
  have hφn : B.ad O.δ ^ n = 1 := pow_eq_one_of_points _ D.θ O.action hθ
  -- The coordinate in the holomorph.
  let c := diagramTwistedCoordinate B O.δ (B.left ρs O.δ)
  have hc : c = inl ρs * inr (B.ad O.δ) := by
    change inl ((B.chart O.δ).symm (B.chart O.δ ρs)) * inr (B.ad O.δ) = _
    rw [Equiv.symm_apply_apply]
  let Tor : Subgroup (D.G.affinePoints 𝔸) :=
    (powMonoidHom r : affinePoints P.S.toGrp 𝔸 →* affinePoints P.S.toGrp 𝔸).ker.map
      (affinePointsTarget P.S.toGrp P.s 𝔸)
  have hTorφ : ∀ g ∈ Tor, B.ad O.δ g ∈ Tor := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨affinePointsTarget P.S.toGrp P.β.asIso.hom 𝔸 x, ?_, (hφs x).symm⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
    rw [← map_pow, hx, map_one]
  have hTorφk (k : ℕ) : ∀ g ∈ Tor, (B.ad O.δ ^ k) g ∈ Tor := by
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      rw [pow_succ', MulAut.mul_apply]
      exact hTorφ _ (ih g hg)
  have hρTor : ρs ∈ Tor := ⟨A.ρ, by rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply]; exact hρ, rfl⟩
  have hpow (k : ℕ) : ∃ g ∈ Tor, c ^ k = inl g * inr (B.ad O.δ ^ k) := by
    induction k with
    | zero => exact ⟨1, Tor.one_mem, by simp⟩
    | succ k ih =>
      obtain ⟨g, hg, hck⟩ := ih
      refine ⟨g * (B.ad O.δ ^ k) ρs, Tor.mul_mem hg (hTorφk k _ hρTor), ?_⟩
      rw [pow_succ, hck, hc]
      refine SemidirectProduct.ext ?_ ?_
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, MonoidHom.id_apply, map_one, mul_one, one_mul]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
          SemidirectProduct.right_inr, one_mul, pow_succ]
  have hcm : c ^ (n * r) = 1 := by
    obtain ⟨g, hg, hcn⟩ := hpow n
    rw [pow_mul, hcn, hφn, map_one, mul_one, ← map_pow]
    obtain ⟨x, hx, rfl⟩ := hg
    rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply] at hx
    rw [← map_pow, hx, map_one, map_one]
  have hadj : adjointHom c = B.ad (B.left ρs O.δ) := by
    rw [hc, adjointHom_inl_mul_inr, B.ad_left]
    rfl
  have hadm : B.ad (B.left ρs O.δ) ^ (n * r) = 1 := by
    rw [← hadj, ← map_pow, hcm, map_one]
  have hαm : α ^ (n * r) = 1 := aut_pow_eq_one _ α hα hadm
  have hm : 0 < n * r := Nat.mul_pos hn hr
  have hmp : (residueChar F).Coprime (n * r) := Nat.Coprime.mul_right hnp hrp
  -- The action of `η` extends to the model.
  have hint : ∃ f : D.M.Hom D.M α.asIso.hom, IsIso f.hom := by
    obtain ⟨s, rfl⟩ := (D.M.mem_integralPoints y).mp hyM
    obtain ⟨f, hf⟩ := O.integral
    let g : D.M.Hom D.M (D.G.innerIso (D.M.integralPointMap s)).hom :=
      ⟨(D.M.group.innerIso s).hom, by rw [baseChange_innerIso_hom, innerIso_hom_comp]; rfl⟩
    refine ⟨f.comp g, ?_⟩
    change IsIso (f.hom ≫ (D.M.group.innerIso s).hom)
    infer_instance
  -- Restriction to `S`.
  have hres : P.s ≫ α.asIso.hom = P.β.asIso.hom ≫ P.s := by
    apply hom_ext_sepClosure
    intro x
    rw [points_comp, points_comp, hαpt, hφs]
    change affinePointsTarget P.S.toGrp P.s 𝔸 A.ρ * _ *
      (affinePointsTarget P.S.toGrp P.s 𝔸 A.ρ)⁻¹ = _
    rw [← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]
  -- The transform by the neutral fixed point `g`.
  have htrans : B.conj (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀)⁻¹
      (B.left ρs O.δ) = B.left (affinePointsTarget D.T.toGrp D.t 𝔸 A.ν) O.δ := by
    set g := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀ with hg
    have hgθ : B.ad O.δ g = g := by
      rw [hφ, hg, ← points_comp, Category.assoc, Category.assoc, D.neutral.comp_eq]
    have hconj := B.conj_chart O.δ ρs g⁻¹
    rw [TraceFormula.twistedConj_apply, inv_inv, map_inv, hgθ] at hconj
    change B.conj g⁻¹ (B.left ρs O.δ) = _
    refine hconj.trans ?_
    change B.left (g * ρs * g⁻¹) O.δ = _
    have hct := conj_points (F := F) (K := SeparableClosure F) (CommGroupScheme.groupHom P.c.hom)
      P.s D.t (GeometricLie.sectionOver (SeparableClosure F) g) P.conjG A.ρ
    rw [DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver] at hct
    rw [A.transform]
    exact congrArg (fun a => B.left a O.δ) hct.symm
  -- The connected fixed group and its intersected model.
  obtain ⟨⟨E, inc, hinc⟩, hfix⟩ := primeToFixed F D.G D.redG hb α (n * r) hm hmp hαm
  obtain ⟨-, hE, -⟩ := hfix E inc hinc
  obtain ⟨⟨N, e, hNr, he, hNi⟩, -⟩ :=
    integralFixed F D.G D.redG D.M D.redM hb α (n * r) hm hmp hαm hint E inc hinc
  obtain ⟨hNu, -⟩ :=
    geometricFixedCoset F D.G D.redG D.M D.redM α (n * r) hm hmp hαm hint E inc hinc N e hNr he
  exact ⟨{
    twist := {
      origin := B.left O.x O.δ
      base := B.left ρs O.δ
      rational := ⟨twistRationalMap F D.G y, ⟨y, rfl⟩, hη.symm⟩
      β := O.originAut
      originAction := O.originAction
      extendsOrigin := O.integral
      α := α
      action := hα
      m := n * r
      pos := hm
      tame := hmp
      power := hαm
      D := E
      i := inc
      neutral := hinc }
    origin := rfl
    action := rfl
    base := rfl
    unit := ⟨twistRationalMap F D.G y, ⟨y, hyM, rfl⟩, hη.symm⟩
    torsion := ⟨n * r, hm, hmp, hcm⟩
    transform := htrans
    integral := hint
    restrict := hres
    red := hE
    model := N
    intersection := ⟨hNr, ⟨e, he⟩, hNi, hNu⟩ }⟩

end DiagramTwistedPointProof

/-- The tame point of the twisted hyperspecial coset exists. -/
theorem diagramTwistedPoint : DiagramTwistedPointStatement.{u, v} := by
  intro F _ _ _ _ _ D hb K Z X B O ε P A
  have := D.redG.isAffineHom
  exact DiagramTwistedPointProof.exists_point hb O A

end Langlands.Endoscopy.Weighted
