import Langlands.AbelianScheme.ChevalleyRanksWellDefinedProof
import Langlands.GroupScheme.RelativeIdentityComponent.GeometricallyConnected
import Langlands.GroupScheme.RelativeIdentityComponent.QuasiCompactOfFibres

/-! # Chevalley quotients of connected fibres and quasi-compactness -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (pullback)

namespace Langlands.AbelianScheme.AffineRankFibre

theorem closed_iso {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H) :
    IsClosedImmersion e.hom.hom.hom.left := by
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso e.hom.hom.hom
  infer_instance

theorem closed_comp {S : Scheme.{u}} {G H J : GroupScheme S}
    {f : G ⟶ H} {g : H ⟶ J} (hf : IsClosedImmersion f.hom.hom.left)
    (hg : IsClosedImmersion g.hom.hom.left) : IsClosedImmersion (f ≫ g).hom.hom.left :=
  inferInstanceAs (IsClosedImmersion (f.hom.hom.left ≫ g.hom.hom.left))

/-- Quasi-compactness from the smooth connected residue fibres. -/
theorem qc {S : Scheme.{u}} [QuasiSeparatedSpace S] (G : GroupScheme S)
    (hs : Smooth G.X.hom) (hc : GeometricallyConnected G.X.hom) : QuasiCompact G.X.hom := by
  have h : ∀ s, Smooth (GroupScheme.RelativeIdentityComponent.residueFiber G s).X.hom :=
    fun s => inferInstanceAs (Smooth (pullback.snd G.X.hom (S.fromSpecResidueField s)))
  apply GroupScheme.RelativeIdentityComponent.quasiCompact_of_residueFibers G h (fun _ => inferInstance)
  intro s
  let H := GroupScheme.RelativeIdentityComponent.residueFiber G s
  have hconn : ConnectedSpace H.X.left := inferInstanceAs (ConnectedSpace (G.X.hom.fiber s))
  have hqc : QuasiCompact (G.X.hom.fiberToSpecResidueField s) :=
    @GroupScheme.quasiCompact_of_smooth_connected (S.residueField s) _ H (h s) hconn
  exact QuasiCompact.compactSpace_of_compactSpace (G.X.hom.fiberToSpecResidueField s)

/-- On a connected geometric fibre take the quotient on the whole group. -/
theorem quotient_at {S : Scheme.{u}} (P : CommGroupScheme S)
    (hs : Smooth P.X.hom) (hc : GeometricallyConnected P.X.hom)
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ S)
    {a t : ℕ} (h : HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t) :
    ∃ (A : AbelianScheme (Spec (CommRingCat.of k)))
      (q : (GroupScheme.baseChange s).obj P.toGrp ⟶ A.toGrp),
      SmoothOfRelativeDimension t (GroupScheme.kernel q).X.hom ∧
        IsAffineHom (GroupScheme.kernel q).X.hom := by
  let G := (CommGroupScheme.baseChange s).obj P
  have : GeometricallyConnected G.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd P.X.hom s))
  obtain ⟨⟨A, q, hq, -, ht⟩, -⟩ := GeometricChevalley.on_component (i := 𝟙 G)
    (GroupScheme.isRelativeIdentityComponent_id_of_geometricallyConnected G.toGrp)
    (inferInstanceAs (Smooth (pullback.snd P.X.hom s))) h
  exact ⟨A, CommGroupScheme.groupHom q, ht, hq.2.2.2.1⟩

end Langlands.AbelianScheme.AffineRankFibre
